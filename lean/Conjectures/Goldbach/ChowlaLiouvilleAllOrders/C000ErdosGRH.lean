import Mathlib

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

/- Analytic bridge, Copyright 2026 Rahil Banthia, Apache-2.0.
Includes work from lsernau/grh-lean at 72fead1, Copyright 2026 Anthropic, PBC.
The latter rewrites work by Levent Alpöge and adapts Mathlib declarations.
See the full notices in ErdosGRH/NOTICE in the cited revision. -/

-- ErdosGRH.Bridge.Defs
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# The bridge: definitions

The argument below takes Dirichlet nonvanishing as an explicit input. The
definition in this file is compatible with the half-plane statement in
the compact GRH proof and requires no changes to the global simp set.

Decidability. Every file that writes `if χ = 1 then … else …` opens `Classical`, so all such terms
use the same instance. Do not mix in other `DecidableEq (DirichletCharacter ℂ N)` instances.
-/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

/-- The half-plane form for every modulus, including imprimitive characters.
This restates the proposition in grh-compact's Statements.lean in this namespace. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- `L(s, χ)` if `χ ≠ 1`, and the continuation of `(s - 1) L(s, χ)` if `χ = 1`: an entire function.
Same definition as `New.entireL` (grh `src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean:69`)
and `entireL` (grh-compact `src/Lib/General/NumberTheory/QuadField.lean:31`), restated so that the
bridge imports only Mathlib. -/
def entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

/-- `entireL χ s / s` if `χ = 1`, else `entireL χ s`. Copied from grh
`src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean:177` (Apache-2.0). Used only inside
`Growth.lean`, to transport `norm_regularL_le_linear`. -/
def regularL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  entireL χ s / if χ = 1 then s else 1

/-- `∑_{1 ≤ n ≤ y} a n`. -/
def psiSum (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n

/-- `ψ₁(y) = ∑_{1 ≤ n ≤ y} a n (y - n)`, which is `∫₀^y psiSum a`. -/
def psi1 (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * ((y : ℂ) - n)

/-- Real-coefficient truncated sums (monotonicity sandwich). -/
def psiR (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n

/-- Real-coefficient once-integrated sums. -/
def psi1R (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (y - n)

/-- The difference kernel `K(s) = ((x+h)^{s+1} - x^{s+1}) / (h s (s+1))`, which equals
`(1/h) ∫_x^{x+h} u^s / s du`. The difference is taken before the contour shift:
differencing after the shift only gives `x^{3/4}`. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

/-- The analytic input of the engine, with every constant uniform in the modulus.
`a` are the coefficients, `E` an entire function whose logarithmic derivative gives the Dirichlet
series of `a` up to a simple pole at `1` of residue `ρ`, nonvanishing on `re s > 1/2` (this field
is the only place GRH enters), with growth controlled by `M` (`M = 4N` for characters mod `N`)
and an absolute lower bound on the line `re s = 2` (the Borel–Carathéodory centres). -/
structure BridgeInput (a : ℕ → ℂ) (E : ℂ → ℂ) (ρ : ℂ) (M : ℝ) : Prop where
  coeff_le : ∀ n, ‖a n‖ ≤ Λ n
  differentiable : Differentiable ℂ E
  hasSum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (ρ / (s - 1) - logDeriv E s)
  ne_zero : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0
  one_le_M : 1 ≤ M
  growth : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖E s‖ ≤ M * (1 + ‖s‖) ^ 2
  lower : ∀ t : ℝ, 1 / 4 ≤ ‖E (2 + t * I)‖

end ErdosGRH
end

-- ErdosGRH.Bridge.PerronKernel
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# The Perron kernel for the once-integrated sum, by Mellin inversion

`∫₀^∞ (1 - u)₊ u^{s-1} du = 1/s - 1/(s+1) = 1/(s(s+1))` for `re s > 0`, and Mathlib's Mellin
inversion gives `(1 - u)₊ = (1/2π) ∫ u^{-(σ+it)} / ((σ+it)(σ+it+1)) dt` for `u > 0`, `σ > 0`.
Absolutely convergent: no truncation, no oscillatory error.
-/

noncomputable section

open Complex MeasureTheory

namespace ErdosGRH

/-- `(1 - u)₊`, complex-valued. -/
def oneSubPos (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

/-- `‖s (s + 1)‖ ≥ ‖s‖² = σ² + t²` on `re s = σ > 0`. -/
theorem sq_add_sq_le_norm_mul {σ t : ℝ} (hσ : 0 < σ) :
    σ ^ 2 + t ^ 2 ≤ ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ := by
  rw [norm_mul]
  have h1 : ‖(σ : ℂ) + t * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h2 : ‖(σ : ℂ) + t * I‖ ≤ ‖(σ : ℂ) + t * I + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  calc σ ^ 2 + t ^ 2 = ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I‖ := by rw [← sq, h1]
    _ ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ := by gcongr

theorem mul_add_one_ne_zero {σ t : ℝ} (hσ : 0 < σ) :
    ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1) ≠ 0 := by
  apply mul_ne_zero
  · exact ne_zero_of_re_pos (by simpa using hσ)
  · exact ne_zero_of_re_pos (by simp; linarith)

/-- On `Ioi 0`, `oneSubPos` is `1_{(0,1]} - 1_{(0,1]} · u`. -/
theorem hasMellin_oneSubPos {s : ℂ} (hs : 0 < s.re) :
    HasMellin oneSubPos s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h3
  have heq : ∀ t ∈ Set.Ioi (0 : ℝ),
      Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℂ)) t -
        Set.indicator (Set.Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ)) t = oneSubPos t := by
    intro t ht
    simp only [oneSubPos]
    by_cases h : t ≤ 1
    · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, h⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Complex.cpow_one,
        max_eq_left (by linarith)]
      push_cast
      ring
    · have hmem : t ∉ Set.Ioc (0 : ℝ) 1 := fun hm ↦ h hm.2
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem,
        max_eq_right (by linarith)]
      simp
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent
    refine h3.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only
    rw [heq t ht]
  · rw [← hval, ← h3.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    simp only
    rw [heq t ht]

/-- `t ↦ 1/‖(σ+it)(σ+it+1)‖` is integrable for `σ > 0` (used by every Fubini step). -/
theorem integrable_inv_norm_mul {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ ↦ 1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by
  set m : ℝ := min (σ ^ 2) 1 with hm
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmσ : m ≤ σ ^ 2 := min_le_left _ _
  have hcont : Continuous (fun t : ℝ ↦ ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by
    fun_prop
  have hpos : ∀ t : ℝ, 0 < ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ := fun t ↦
    norm_pos_iff.2 (mul_add_one_ne_zero hσ)
  refine (integrable_inv_one_add_sq.const_mul (1 / m)).mono' ?_ ?_
  · exact (continuous_const.div hcont (fun t ↦ (hpos t).ne')).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by have := hpos t; positivity)]
    have h1 := sq_add_sq_le_norm_mul (t := t) hσ
    have h2 : m * (1 + t ^ 2) ≤ σ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
    calc 1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ ≤ 1 / (m * (1 + t ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) (h2.trans h1)
      _ = 1 / m * (1 + t ^ 2)⁻¹ := by field_simp

/-- Perron kernel by Mellin inversion. -/
theorem perron_kernel {u σ : ℝ} (hu : 0 < u) (hσ : 0 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (u : ℂ) ^ (-((σ : ℂ) + t * I)) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) = oneSubPos u := by
  have hre : ∀ t : ℝ, 0 < ((σ : ℂ) + t * I).re := fun t ↦ by simpa using hσ
  have hM : ∀ t : ℝ, mellin oneSubPos ((σ : ℂ) + t * I) =
      1 / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) :=
    fun t ↦ (hasMellin_oneSubPos (hre t)).2
  have hconv : MellinConvergent oneSubPos (σ : ℂ) :=
    (hasMellin_oneSubPos (by simpa using hσ)).1
  have hvert : Complex.VerticalIntegrable (mellin oneSubPos) σ := by
    unfold Complex.VerticalIntegrable
    have hfun : (fun y : ℝ ↦ mellin oneSubPos ((σ : ℂ) + y * I)) =
        fun y : ℝ ↦ 1 / (((σ : ℂ) + (y : ℂ) * I) * ((σ : ℂ) + (y : ℂ) * I + 1)) := funext hM
    rw [hfun]
    refine (integrable_inv_norm_mul hσ).mono' ?_ ?_
    · exact (continuous_const.div (by fun_prop)
        (fun y ↦ mul_add_one_ne_zero hσ)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun y ↦ ?_)
      rw [norm_div, norm_one]
  have hcont : ContinuousAt oneSubPos u :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).max continuous_const)).continuousAt
  have hinv := mellinInv_mellin_eq σ oneSubPos hu hconv hvert hcont
  rw [← hinv, mellinInv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t ↦ ?_))
  simp only [smul_eq_mul]
  rw [hM t, mul_one_div]

/-- `(y - v)₊ = (1/2π) ∫ y^{s+1} v^{-s} / (s(s+1)) dt`, `s = σ + it`: `perron_kernel` at `u = v/y`. -/
theorem perron_kernel_scaled {y v σ : ℝ} (hy : 0 < y) (hv : 0 < v) (hσ : 0 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (v : ℂ) ^ (-((σ : ℂ) + t * I)) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) = ((max (y - v) 0 : ℝ) : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hpt : ∀ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (v : ℂ) ^ (-((σ : ℂ) + t * I)) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      (y : ℂ) * (((v / y : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
    intro t
    have hv' : (v : ℂ) = ((v / y : ℝ) : ℂ) * (y : ℂ) := by
      push_cast
      field_simp
    rw [hv', Complex.mul_cpow_ofReal_nonneg (div_nonneg hv.le hy.le) hy.le]
    have hAC : (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (y : ℂ) ^ (-((σ : ℂ) + t * I)) = y := by
      rw [← Complex.cpow_add _ _ hy0]
      have : (σ : ℂ) + t * I + 1 + -((σ : ℂ) + t * I) = 1 := by ring
      rw [this, Complex.cpow_one]
    calc (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (((v / y : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) *
          (y : ℂ) ^ (-((σ : ℂ) + t * I))) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
        = ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (y : ℂ) ^ (-((σ : ℂ) + t * I))) *
            ((v / y : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) /
              (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by ring
      _ = _ := by rw [hAC]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    ← mul_smul_comm, perron_kernel (div_pos hv hy) hσ, oneSubPos, ← ofReal_mul]
  congr 1
  rw [mul_max_of_nonneg _ _ hy.le, mul_zero]
  congr 1
  field_simp

end ErdosGRH
end

-- ErdosGRH.Bridge.HolLog
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# A holomorphic logarithm on a disc where `f ≠ 0`

`logDeriv f = f'/f` is holomorphic on the ball, so it has a primitive there (Morera on a disc,
Mathlib `DifferentiableOn.isExactOn_ball`); `f · exp(-g)` has zero derivative, hence is constant on
the (preconnected) ball. Pure complex analysis: no L-functions.
-/

noncomputable section

open Complex

namespace ErdosGRH

/-- A holomorphic logarithm of a nonvanishing holomorphic function on a disc, normalised at the
centre. If `R ≤ 0` the ball is empty and `g = 0` works. -/
theorem exists_log_of_ne_zero_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hf0 : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c R) ∧ g c = 0 ∧
      ∀ z ∈ Metric.ball c R, f z = f c * Complex.exp (g z) ∧ deriv g z = logDeriv f z := by
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, ?_, rfl, ?_⟩
    · rw [Metric.ball_eq_empty.2 hR]
      exact differentiableOn_empty
    · intro z hz
      rw [Metric.ball_eq_empty.2 hR] at hz
      exact absurd hz (Set.notMem_empty z)
  set U := Metric.ball c R with hU_def
  have hU : IsOpen U := Metric.isOpen_ball
  have hcU : c ∈ U := Metric.mem_ball_self hR
  have hLD : DifferentiableOn ℂ (logDeriv f) U := by
    have hd : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
    have h2 : DifferentiableOn ℂ (fun z ↦ deriv f z / f z) U := hd.div hf hf0
    exact h2.congr (fun z _ ↦ logDeriv_apply f z)
  obtain ⟨g, hgc, hg⟩ := hLD.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn ℂ g U :=
    fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt
  have hFd : DifferentiableOn ℂ (fun z ↦ f z * Complex.exp (-g z)) U :=
    hf.mul hgd.neg.cexp
  have hF' : U.EqOn (deriv (fun z ↦ f z * Complex.exp (-g z))) 0 := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hgz := hg z hz
    have hprod : HasDerivAt (fun y ↦ f y * Complex.exp (-g y))
        (deriv f z * Complex.exp (-g z) + f z * (Complex.exp (-g z) * -logDeriv f z)) z :=
      hfz.mul hgz.neg.cexp
    rw [hprod.deriv, logDeriv_apply, Pi.zero_apply]
    field_simp [hf0 z hz]
    ring
  have hconst : ∀ z ∈ U, f z * Complex.exp (-g z) = f c * Complex.exp (-g c) := fun z hz ↦
    hU.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hFd hF' hz hcU
  refine ⟨g, hgd, hgc, fun z hz ↦ ⟨?_, (hg z hz).deriv⟩⟩
  have h := hconst z hz
  rw [hgc, neg_zero, Complex.exp_zero, mul_one] at h
  calc f z = f z * Complex.exp (-g z) * Complex.exp (g z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = f c * Complex.exp (g z) := by rw [h]

end ErdosGRH
end

-- ErdosGRH.Bridge.Perron
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Perron's formula for `ψ₁`, on the line `re s = 2`

`ψ₁(y) = (1/2π) ∫ L(a, 2+it) y^{3+it} / ((2+it)(3+it)) dt`: sum `perron_kernel_scaled` over `n`
against `a n`, and swap sum and integral (absolutely convergent since `‖a n‖ ≤ Λ n`).
The work is done on a general line `re s = σ > 1` and specialised to `σ = 2`.
-/

noncomputable section

open Complex MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosGRH

theorem summable_norm_coeff_div {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ σ) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hnorm : Summable (fun n ↦ ‖LSeries.term (fun n ↦ (Λ n : ℂ)) σ n‖) :=
    summable_norm_iff.2 hsum
  refine hnorm.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn
    simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · simp only [ofReal_re]
    gcongr
    calc ‖a n‖ ≤ Λ n := ha n
      _ = ‖(Λ n : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem coeff_zero_eq_zero {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) : a 0 = 0 := by
  have h := ha 0
  simp only [ArithmeticFunction.map_zero] at h
  exact norm_le_zero_iff.1 h

/-- `‖L(a, σ + it)‖ ≤ ∑ ‖a n‖ / n^σ`. -/
theorem norm_LSeries_le_tsum {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries a (σ + t * I)‖ ≤ ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ σ := by
  have hsum := summable_norm_coeff_div ha hσ
  have hterm : ∀ n : ℕ, ‖LSeries.term a (σ + t * I) n‖ ≤ ‖a n‖ / (n : ℝ) ^ σ := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · positivity
    · simp
  exact tsum_of_norm_bounded hsum.hasSum hterm

/-- The abscissa of absolute convergence of `a` is at most `1`... we only need `< σ`. -/
theorem abscissa_lt {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {σ : ℝ} (hσ : 1 < σ) :
    LSeries.abscissaOfAbsConv a < σ := by
  set σ' : ℝ := (1 + σ) / 2 with hσ'
  have h1 : 1 < σ' := by rw [hσ']; linarith
  have h2 : σ' < σ := by rw [hσ']; linarith
  have hs : LSeriesSummable a σ' := by
    have hsum := summable_norm_coeff_div ha h1
    unfold LSeriesSummable
    refine Summable.of_norm_bounded hsum (fun n ↦ ?_)
    rw [LSeries.norm_term_eq]
    split_ifs
    · positivity
    · simp
  calc LSeries.abscissaOfAbsConv a ≤ ((σ' : ℂ).re : EReal) := hs.abscissaOfAbsConv_le
    _ < σ := by simpa using h2

theorem continuous_LSeries_line {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {σ : ℝ} (hσ : 1 < σ) :
    Continuous (fun t : ℝ ↦ LSeries a (σ + t * I)) := by
  have hab := abscissa_lt ha hσ
  rw [continuous_iff_continuousAt]
  intro t
  have hmem : (σ + t * I : ℂ) ∈ {s : ℂ | LSeries.abscissaOfAbsConv a < s.re} := by
    simpa using hab
  have hd := (LSeries_differentiableOn a).differentiableAt
    ((isOpen_re_gt_EReal _).mem_nhds hmem)
  have hc : ContinuousAt (fun t : ℝ ↦ (σ : ℂ) + t * I) t := by fun_prop
  exact hd.continuousAt.comp_of_eq hc rfl

theorem continuous_cpow_line {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  exact ((by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + t * I + 1).const_cpow
    (Or.inl hy0)).div (by fun_prop) (fun t ↦ mul_add_one_ne_zero hσ)

theorem norm_cpow_line {y σ : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖(y : ℂ) ^ ((σ : ℂ) + t * I + 1)‖ = y ^ (σ + 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

/-- The integrand of the Perron formula on `re s = σ > 1` is integrable. -/
theorem integrable_LSeries_mul {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {y σ : ℝ} (hy : 0 < y)
    (hσ : 1 < σ) :
    Integrable (fun t : ℝ ↦ LSeries a (σ + t * I) *
      ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))) := by
  have hσ0 : 0 < σ := by linarith
  set S : ℝ := ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ σ with hS
  refine ((integrable_inv_norm_mul hσ0).const_mul (S * y ^ (σ + 1))).mono' ?_ ?_
  · exact ((continuous_LSeries_line ha hσ).mul (continuous_cpow_line hy hσ0)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ↦ ?_)
    rw [norm_mul, norm_div, norm_cpow_line hy]
    have h1 := norm_LSeries_le_tsum ha hσ t
    have hpos : 0 < ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ :=
      norm_pos_iff.2 (mul_add_one_ne_zero hσ0)
    calc ‖LSeries a (σ + t * I)‖ * (y ^ (σ + 1) / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖)
        ≤ S * (y ^ (σ + 1) / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by gcongr
      _ = S * y ^ (σ + 1) * (1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by ring

/-- Perron's formula on a general line `re s = σ > 1`. -/
theorem psi1_eq_integral_of_one_lt {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {y σ : ℝ} (hy : 0 < y)
    (hσ : 1 < σ) :
    psi1 a y = (1 / (2 * Real.pi)) • ∫ t : ℝ, LSeries a (σ + t * I) *
      ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hσ0 : 0 < σ := by linarith
  have ha0 := coeff_zero_eq_zero ha
  set K : ℝ → ℂ := fun t ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
    (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) with hK
  set F : ℕ → ℝ → ℂ := fun n t ↦ a n * (n : ℂ) ^ (-((σ : ℂ) + t * I)) * K t with hF
  have hLS : ∀ t : ℝ, LSeries a (σ + t * I) * K t = ∑' n, F n t := by
    intro t
    rw [LSeries, ← tsum_mul_right]
    congr 1
    ext n
    rw [LSeries.term_def₀ ha0]
  set g : ℝ → ℝ := fun t ↦ 1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ with hg
  have hgint : Integrable g := integrable_inv_norm_mul hσ0
  have hFnorm : ∀ n t, ‖F n t‖ = ‖a n‖ / (n : ℝ) ^ σ * (y ^ (σ + 1) * g t) := by
    intro n t
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · simp only [F, K, g]
      rw [norm_mul, norm_mul, norm_div, norm_cpow_line hy,
        Complex.norm_natCast_cpow_of_pos hn]
      simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
      field_simp
  have hFcont : ∀ n, Continuous (F n) := by
    intro n
    have h1 : Continuous fun t : ℝ ↦ (n : ℂ) ^ (-((σ : ℂ) + t * I)) := by
      refine (by fun_prop : Continuous fun t : ℝ ↦ -((σ : ℂ) + t * I)).const_cpow (Or.inr ?_)
      intro t h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (continuous_const.mul h1).mul (continuous_cpow_line hy hσ0)
  have hFint : ∀ n, Integrable (F n) := by
    intro n
    refine (hgint.const_mul (‖a n‖ / (n : ℝ) ^ σ * y ^ (σ + 1))).mono'
      (hFcont n).aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
    rw [hFnorm]
    ring_nf
    exact le_rfl
  have hsum : Summable fun n ↦ ∫ t, ‖F n t‖ := by
    have : (fun n ↦ ∫ t, ‖F n t‖) = fun n ↦ ‖a n‖ / (n : ℝ) ^ σ * (y ^ (σ + 1) * ∫ t, g t) := by
      ext n
      simp_rw [hFnorm n]
      rw [integral_const_mul, integral_const_mul]
    rw [this]
    exact (summable_norm_coeff_div ha hσ).mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hFint hsum
  have hterm : ∀ n, ∫ t, F n t = ((2 * Real.pi : ℝ) : ℂ) * (a n * ((max (y - n) 0 : ℝ) : ℂ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hG := perron_kernel_scaled hy hn' hσ0
      have h1 : ∫ t, F n t = a n * ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) *
          ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) /
            (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by
        rw [← integral_const_mul]
        congr 1
        ext t
        simp only [F, K, ofReal_natCast]
        ring
      have h2 : ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) /
            (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
          ((2 * Real.pi : ℝ) : ℂ) * ((max (y - n) 0 : ℝ) : ℂ) := by
        rw [← hG, Complex.real_smul, ← mul_assoc, ← ofReal_mul]
        have hpi : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by
          field_simp
        rw [hpi, ofReal_one, one_mul]
      rw [h1, h2]
      ring
  have hfinite : ∑' n, a n * ((max (y - n) 0 : ℝ) : ℂ) = psi1 a y := by
    rw [psi1, tsum_eq_sum (s := Finset.Icc 1 ⌊y⌋₊)]
    · refine Finset.sum_congr rfl (fun n hn ↦ ?_)
      rw [Finset.mem_Icc] at hn
      have hle : (n : ℝ) ≤ y := (Nat.le_floor_iff hy.le).1 hn.2
      rw [max_eq_left (by linarith)]
      push_cast
      ring
    · intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [ha0]
      · have hlt : ⌊y⌋₊ < n := by
          by_contra hcon
          exact hn (Finset.mem_Icc.2 ⟨hpos, not_lt.1 hcon⟩)
        have hyn : y < n := (Nat.floor_lt hy.le).1 hlt
        rw [max_eq_right (by linarith)]
        simp
  calc psi1 a y = ∑' n, a n * ((max (y - n) 0 : ℝ) : ℂ) := hfinite.symm
    _ = (1 / (2 * Real.pi)) • ∑' n, ∫ t, F n t := by
        simp_rw [hterm]
        rw [tsum_mul_left, Complex.real_smul, ← mul_assoc, ← ofReal_mul]
        have hpi : 1 / (2 * Real.pi) * (2 * Real.pi) = 1 := by field_simp
        rw [hpi, ofReal_one, one_mul]
    _ = (1 / (2 * Real.pi)) • ∫ t : ℝ, LSeries a (σ + t * I) * K t := by
        rw [hswap]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall (fun t ↦ (hLS t).symm))

theorem psi1_eq_integral {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {y : ℝ} (hy : 0 < y) :
    psi1 a y = (1 / (2 * Real.pi)) • ∫ t : ℝ, LSeries a (2 + t * I) *
      ((y : ℂ) ^ ((2 : ℂ) + t * I + 1) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) := by
  have h := psi1_eq_integral_of_one_lt ha hy (σ := 2) one_lt_two
  simpa using h

/-- The averaged sum `(ψ₁(x+h) - ψ₁(x))/h` as one integral against the difference kernel. -/
theorem psi1_diff_eq_integral {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {x h : ℝ} (hx : 0 < x)
    (hh : 0 < h) :
    (psi1 a (x + h) - psi1 a x) / h =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, LSeries a (2 + t * I) * kernel x h (2 + t * I) := by
  have hxh : 0 < x + h := by linarith
  have hint : ∀ {y : ℝ}, 0 < y → Integrable (fun t : ℝ ↦ LSeries a (2 + t * I) *
      ((y : ℂ) ^ ((2 : ℂ) + t * I + 1) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
    intro y hy
    have h := integrable_LSeries_mul ha hy (σ := 2) one_lt_two
    simpa using h
  rw [psi1_eq_integral ha hxh, psi1_eq_integral ha hx, ← smul_sub,
    ← integral_sub (hint hxh) (hint hx)]
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [Complex.real_smul, Complex.real_smul, mul_div_assoc, ← integral_div]
  congr 2
  ext t
  rw [kernel]
  have hs0 : (2 : ℂ) + t * I ≠ 0 := ne_zero_of_re_pos (by simp)
  have hs1 : (2 : ℂ) + t * I + 1 ≠ 0 := ne_zero_of_re_pos (by simp; norm_num)
  field_simp

end ErdosGRH
end

-- ErdosGRH.Bridge.VerticalBound
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Real-variable integral estimates for the line `re s = 1/2 + δ`

With `T = X/h ≥ 1`, on each half-line: on `(0, T]` use `‖K‖ ≤ X^σ / max(1/2, t)` and
`log(M(t+5)) ≤ log(M(T+5)) =: L_M`, so the piece is at most `2 B L_M X^σ log(2T+1)`; on `(T, ∞)`
use `‖K‖ ≤ 2X^{σ+1}/(h(1/4 + t²)) ≤ 2 X^σ T / t²` and `log(M(t+5)) ≤ L_M + log(t/T)`, and
`∫_T^∞ (L + log(t/T))/t² dt = (L+1)/T` (an explicit antiderivative). Total, both halves:
`4 B X^σ (L_M log(2T+1) + L_M + 1) ≤ 20 B X^σ L_M log(T+5)`.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace ErdosGRH

/-- `∫₀^T dt/(1/2 + t) = log(2T + 1)`. -/
theorem integral_inv_half_add {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, 1 / (1 / 2 + t) = Real.log (2 * T + 1) := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := T) (fun t : ℝ ↦ 1 / t) (1 / 2)
  rw [h, add_zero, integral_one_div_of_pos (by norm_num) (by linarith)]
  congr 1
  field_simp
  ring

/-- Antiderivative for the tail: `d/dt [-(L + log(t/T) + 1)/t] = (L + log(t/T))/t²`. -/
theorem hasDerivAt_tail {T L t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ -(L + Real.log (t / T) + 1) / t)
      ((L + Real.log (t / T)) / t ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / T) (1 / T) t := (hasDerivAt_id t).div_const T
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t / T)) (1 / T / (t / T)) t :=
    h1.log (div_ne_zero ht.ne' hT.ne')
  have h3 : HasDerivAt (fun t : ℝ ↦ -(L + Real.log (t / T) + 1)) (-(1 / T / (t / T))) t :=
    ((h2.const_add L).add_const 1).neg
  have h4 : HasDerivAt (fun t : ℝ ↦ -(L + Real.log (t / T) + 1) / t)
      ((-(1 / T / (t / T)) * t - -(L + Real.log (t / T) + 1) * 1) / t ^ 2) t :=
    h3.div (hasDerivAt_id t) ht.ne'
  convert h4 using 1
  field_simp
  ring

theorem tendsto_tail {T L : ℝ} (hT : 0 < T) :
    Tendsto (fun t : ℝ ↦ -(L + Real.log (t / T) + 1) / t) atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc : Tendsto (fun t : ℝ ↦ (L + 1 - Real.log T) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsum := (hc.add hlog).neg
  rw [add_zero, neg_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.log_div ht.ne' hT.ne']
  field_simp
  ring

theorem tail_deriv_nonneg {T L t : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (ht : T ≤ t) :
    0 ≤ (L + Real.log (t / T)) / t ^ 2 := by
  have : 0 ≤ Real.log (t / T) := Real.log_nonneg (by rw [le_div_iff₀ hT]; linarith)
  positivity

/-- `∫_T^∞ (L + log(t/T))/t² dt = (L + 1)/T`. -/
theorem integral_tail_eq {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) :
    ∫ t in Ioi T, (L + Real.log (t / T)) / t ^ 2 = (L + 1) / T := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t ht ↦ hasDerivAt_tail hT (lt_of_lt_of_le hT ht))
    (fun t ht ↦ tail_deriv_nonneg hT hL (le_of_lt ht)) (tendsto_tail hT)]
  rw [div_self hT.ne', Real.log_one]
  ring

theorem integrableOn_tail {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) :
    IntegrableOn (fun t ↦ (L + Real.log (t / T)) / t ^ 2) (Ioi T) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t ht ↦ hasDerivAt_tail hT (lt_of_lt_of_le hT ht))
    (fun t ht ↦ tail_deriv_nonneg hT hL (le_of_lt ht)) (tendsto_tail hT)

/-- Pointwise domination of the contour-shift majorant by `(1 + |t|)^{-3/2}`. -/
theorem log_div_sq_le {M : ℝ} (hM : 1 ≤ M) (t : ℝ) :
    0 ≤ Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2) ∧
      Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2) ≤
        8 * (Real.log M + 6) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have ht0 := abs_nonneg t
  have hM0 : 0 < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hden : 0 < 1 / 4 + t ^ 2 := by positivity
  have hpos : 1 ≤ M * (|t| + 5) := by nlinarith
  have hnum0 : 0 ≤ Real.log (M * (|t| + 5)) := Real.log_nonneg hpos
  refine ⟨div_nonneg hnum0 hden.le, ?_⟩
  set u : ℝ := 1 + |t| with hu
  have hu1 : 1 ≤ u := by rw [hu]; linarith
  have hu0 : 0 < u := by linarith
  have hsqrt1 : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  -- the logarithm
  have hlog1 : Real.log (M * (|t| + 5)) = Real.log M + Real.log (|t| + 5) :=
    Real.log_mul hM0.ne' (by positivity)
  have hlog2 : Real.log (|t| + 5) ≤ (|t| + 5) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hlog3 : (|t| + 5) ^ (1 / 2 : ℝ) ≤ (5 * u) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by rw [hu]; linarith) (by norm_num)
  have hlog4 : (5 * u) ^ (1 / 2 : ℝ) ≤ 3 * u ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hu0.le]
    have : (5 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h0 : 0 ≤ u ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  have hnum : Real.log (M * (|t| + 5)) ≤ (Real.log M + 6) * u ^ (1 / 2 : ℝ) := by
    rw [hlog1]
    have : Real.log M ≤ Real.log M * u ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hlogM hsqrt1
    nlinarith
  -- the denominator
  have hden2 : u ^ 2 ≤ 8 * (1 / 4 + t ^ 2) := by
    rw [hu]
    have : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| - 1)]
  have hrpow : u ^ (1 / 2 : ℝ) / u ^ 2 = u ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hu0]
    norm_num
  calc Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)
      ≤ (Real.log M + 6) * u ^ (1 / 2 : ℝ) / (u ^ 2 / 8) := by
        apply div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
    _ = 8 * (Real.log M + 6) * (u ^ (1 / 2 : ℝ) / u ^ 2) := by
        field_simp
    _ = 8 * (Real.log M + 6) * u ^ (-(3 / 2 : ℝ)) := by rw [hrpow]

/-- Domination for the contour shift. -/
theorem integrable_log_div_sq {M : ℝ} (hM : 1 ≤ M) :
    Integrable (fun t : ℝ ↦ Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) := by
  have hdom : Integrable (fun t : ℝ ↦ 8 * (Real.log M + 6) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (by norm_num)).const_mul _
  refine hdom.mono' ?_ (Filter.Eventually.of_forall (fun t ↦ ?_))
  · have hc : Continuous (fun t : ℝ ↦ Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) := by
      have hd : Continuous (fun t : ℝ ↦ 1 / 4 + t ^ 2) := by fun_prop
      have hn : Continuous (fun t : ℝ ↦ M * (|t| + 5)) := by fun_prop
      refine (hn.log ?_).div hd (fun t ↦ by positivity)
      intro t
      have : 0 < M * (|t| + 5) := by have := abs_nonneg t; nlinarith
      exact this.ne'
    exact hc.aestronglyMeasurable
  · have h := log_div_sq_le hM t
    rw [Real.norm_of_nonneg h.1, Real.norm_eq_abs]
    exact h.2

/-- Decay for the horizontal sides. -/
theorem tendsto_log_div_sq {M : ℝ} (hM : 1 ≤ M) :
    Tendsto (fun t : ℝ ↦ Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 + ‖t‖) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop
  have h2 : Tendsto (fun t : ℝ ↦ (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) (cocompact ℝ) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp h1
  have h3 := h2.const_mul (8 * (Real.log M + 6))
  rw [mul_zero] at h3
  refine squeeze_zero (fun t ↦ (log_div_sq_le hM t).1) (fun t ↦ ?_) h3
  have h := (log_div_sq_le hM t).2
  rw [Real.norm_eq_abs]
  exact h

set_option maxHeartbeats 700000 in
/-- One half-line. -/
theorem norm_setIntegral_Ioi_zero_le {G : ℝ → ℂ} {M X h σ B : ℝ}
    (hM : 1 ≤ M) (hh : 0 < h) (hhX : h ≤ X) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hG : IntegrableOn G (Ioi 0))
    (h1 : ∀ t : ℝ, 0 < t → ‖G t‖ ≤ B * Real.log (M * (t + 5)) * (X ^ σ / max (1 / 2) t))
    (h2 : ∀ t : ℝ, 0 < t →
      ‖G t‖ ≤ B * Real.log (M * (t + 5)) * (2 * X ^ (σ + 1) / (h * (1 / 4 + t ^ 2)))) :
    ‖∫ t in Ioi 0, G t‖ ≤ 2 * B * X ^ σ * (Real.log (M * (X / h + 5)) *
      Real.log (2 * (X / h) + 1) + Real.log (M * (X / h + 5)) + 1) := by
  set T : ℝ := X / h with hT_def
  have hX : 0 < X := lt_of_lt_of_le hh hhX
  have hT1 : 1 ≤ T := by rw [hT_def, le_div_iff₀ hh]; linarith
  have hT0 : 0 < T := by linarith
  have hM0 : 0 < M := by linarith
  set LM : ℝ := Real.log (M * (T + 5)) with hLM
  have hLM0 : 0 ≤ LM := Real.log_nonneg (by nlinarith)
  have hXσ : 0 ≤ X ^ σ := by positivity
  -- split at T
  have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT0.le).symm
  have hG1 : IntegrableOn G (Ioc 0 T) := hG.mono_set Ioc_subset_Ioi_self
  have hG2 : IntegrableOn G (Ioi T) := hG.mono_set (Ioi_subset_Ioi hT0.le)
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hG1 hG2]
  -- middle piece
  have hmid : ‖∫ t in Ioc 0 T, G t‖ ≤ 2 * B * LM * X ^ σ * Real.log (2 * T + 1) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 2 * B * LM * X ^ σ * (1 / (1 / 2 + t))) (Icc 0 T) := by
      have hd : ContinuousOn (fun t : ℝ ↦ 1 / 2 + t) (Icc 0 T) := by fun_prop
      have hn : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 T) := continuousOn_const
      refine continuousOn_const.mul (hn.div hd (fun t ht ↦ ?_))
      have := ht.1
      change (1 : ℝ) / 2 + t ≠ 0
      positivity
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * B * LM * X ^ σ * (1 / (1 / 2 + t))) (Ioc 0 T) :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc ‖∫ t in Ioc 0 T, G t‖ ≤ ∫ t in Ioc 0 T, 2 * B * LM * X ^ σ * (1 / (1 / 2 + t)) := by
          refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioc).2
            (Filter.Eventually.of_forall (fun t ht ↦ ?_)))
          have ht0 : 0 < t := ht.1
          have hLt : Real.log (M * (t + 5)) ≤ LM :=
            Real.log_le_log (by positivity) (by nlinarith [ht.2])
          have hLt0 : 0 ≤ Real.log (M * (t + 5)) := Real.log_nonneg (by nlinarith)
          have hmax : 1 / max (1 / 2) t ≤ 2 * (1 / (1 / 2 + t)) := by
            rw [div_le_iff₀ (by positivity)]
            have : 1 / 2 + t ≤ 2 * max (1 / 2) t := by
              have := le_max_left (1 / 2 : ℝ) t
              have := le_max_right (1 / 2 : ℝ) t
              linarith
            rw [show 2 * (1 / (1 / 2 + t)) * max (1 / 2) t = 2 * max (1 / 2) t / (1 / 2 + t) by
              ring]
            rw [le_div_iff₀ (by positivity)]
            linarith
          calc ‖G t‖ ≤ B * Real.log (M * (t + 5)) * (X ^ σ / max (1 / 2) t) := h1 t ht0
            _ = B * Real.log (M * (t + 5)) * X ^ σ * (1 / max (1 / 2) t) := by ring
            _ ≤ B * LM * X ^ σ * (2 * (1 / (1 / 2 + t))) := by gcongr
            _ = 2 * B * LM * X ^ σ * (1 / (1 / 2 + t)) := by ring
      _ = 2 * B * LM * X ^ σ * Real.log (2 * T + 1) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hT0.le,
            integral_inv_half_add hT0.le]
  -- tail piece
  have htail : ‖∫ t in Ioi T, G t‖ ≤ 2 * B * X ^ σ * (LM + 1) := by
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * B * X ^ σ * T * ((LM + Real.log (t / T)) / t ^ 2))
        (Ioi T) := (integrableOn_tail hT0 hLM0).const_mul _
    calc ‖∫ t in Ioi T, G t‖
        ≤ ∫ t in Ioi T, 2 * B * X ^ σ * T * ((LM + Real.log (t / T)) / t ^ 2) := by
          refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioi).2
            (Filter.Eventually.of_forall (fun t ht ↦ ?_)))
          have htT : T < t := ht
          have ht0 : 0 < t := by linarith
          have hLt0 : 0 ≤ Real.log (M * (t + 5)) := Real.log_nonneg (by nlinarith)
          have hLt : Real.log (M * (t + 5)) ≤ LM + Real.log (t / T) := by
            rw [hLM, ← Real.log_mul (by positivity) (by positivity)]
            apply Real.log_le_log (by positivity)
            rw [show M * (T + 5) * (t / T) = M * (t + 5 * t / T) by field_simp]
            have : 5 ≤ 5 * t / T := by rw [le_div_iff₀ hT0]; linarith
            nlinarith
          have hK : 2 * X ^ (σ + 1) / (h * (1 / 4 + t ^ 2)) ≤ 2 * X ^ σ * T / t ^ 2 := by
            rw [Real.rpow_add_one hX.ne', hT_def]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : t ^ 2 ≤ 1 / 4 + t ^ 2 := by linarith
            have hXσ' : 0 ≤ X ^ σ * X := by positivity
            calc 2 * (X ^ σ * X) * t ^ 2 ≤ 2 * (X ^ σ * X) * (1 / 4 + t ^ 2) := by gcongr
              _ = 2 * X ^ σ * (X / h) * (h * (1 / 4 + t ^ 2)) := by field_simp
          have hlogtT : 0 ≤ Real.log (t / T) :=
            Real.log_nonneg (by rw [le_div_iff₀ hT0]; linarith)
          calc ‖G t‖ ≤ B * Real.log (M * (t + 5)) *
                (2 * X ^ (σ + 1) / (h * (1 / 4 + t ^ 2))) := h2 t ht0
            _ ≤ B * (LM + Real.log (t / T)) * (2 * X ^ σ * T / t ^ 2) := by gcongr
            _ = 2 * B * X ^ σ * T * ((LM + Real.log (t / T)) / t ^ 2) := by ring
      _ = 2 * B * X ^ σ * (LM + 1) := by
          rw [integral_const_mul, integral_tail_eq hT0 hLM0]
          field_simp
  calc ‖(∫ t in Ioc 0 T, G t) + ∫ t in Ioi T, G t‖
      ≤ ‖∫ t in Ioc 0 T, G t‖ + ‖∫ t in Ioi T, G t‖ := norm_add_le _ _
    _ ≤ 2 * B * LM * X ^ σ * Real.log (2 * T + 1) + 2 * B * X ^ σ * (LM + 1) := add_le_add hmid htail
    _ = 2 * B * X ^ σ * (LM * Real.log (2 * T + 1) + LM + 1) := by ring

/-- The combined estimate on one vertical line, for any `F` dominated by
`B · log(M(|t|+5)) · min(kernel bounds)`. -/
theorem norm_integral_le_of_kernel_bound {F : ℝ → ℂ} {M X h σ B : ℝ}
    (hM : 1 ≤ M) (hh : 0 < h) (hhX : h ≤ X) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hF : Integrable F)
    (h1 : ∀ t : ℝ, ‖F t‖ ≤ B * Real.log (M * (|t| + 5)) * (X ^ σ / max (1 / 2) |t|))
    (h2 : ∀ t : ℝ, ‖F t‖ ≤
      B * Real.log (M * (|t| + 5)) * (2 * X ^ (σ + 1) / (h * (1 / 4 + t ^ 2)))) :
    ‖∫ t : ℝ, F t‖ ≤ 20 * B * X ^ σ * Real.log (M * (X / h + 5)) * Real.log (X / h + 5) := by
  set T : ℝ := X / h with hT_def
  have hX : 0 < X := lt_of_lt_of_le hh hhX
  have hT1 : 1 ≤ T := by rw [hT_def, le_div_iff₀ hh]; linarith
  have hM0 : 0 < M := by linarith
  set LM : ℝ := Real.log (M * (T + 5)) with hLM
  set LT : ℝ := Real.log (T + 5) with hLT
  have hlog6 : 1 < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hLM1 : 1 ≤ LM := by
    have : Real.log 6 ≤ LM := Real.log_le_log (by norm_num) (by nlinarith)
    linarith
  have hLT1 : 1 ≤ LT := by
    have : Real.log 6 ≤ LT := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hXσ : 0 ≤ X ^ σ := by positivity
  -- the two half-lines
  have hpos := norm_setIntegral_Ioi_zero_le (G := F) hM hh hhX hσ hB hF.integrableOn
    (fun t ht ↦ by have := h1 t; rwa [abs_of_pos ht] at this)
    (fun t ht ↦ by have := h2 t; rwa [abs_of_pos ht] at this)
  have hneg := norm_setIntegral_Ioi_zero_le (G := fun t ↦ F (-t)) hM hh hhX hσ hB
    hF.comp_neg.integrableOn
    (fun t ht ↦ by have := h1 (-t); rwa [abs_neg, abs_of_pos ht] at this)
    (fun t ht ↦ by have := h2 (-t); rwa [abs_neg, abs_of_pos ht, neg_sq] at this)
  have hIic : ∫ t in Iic (0 : ℝ), F t = ∫ t in Ioi (0 : ℝ), F (-t) := by
    rw [integral_comp_neg_Ioi, neg_zero]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hF, compl_Ioi, hIic]
  have hlog2T : Real.log (2 * T + 1) ≤ 2 * LT := by
    rw [hLT, ← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    norm_num
    nlinarith
  calc ‖(∫ t in Ioi 0, F t) + ∫ t in Ioi 0, F (-t)‖
      ≤ ‖∫ t in Ioi 0, F t‖ + ‖∫ t in Ioi 0, F (-t)‖ := norm_add_le _ _
    _ ≤ 2 * B * X ^ σ * (LM * Real.log (2 * T + 1) + LM + 1) +
        2 * B * X ^ σ * (LM * Real.log (2 * T + 1) + LM + 1) := add_le_add hpos hneg
    _ = 4 * (B * X ^ σ) * (LM * Real.log (2 * T + 1) + LM + 1) := by ring
    _ ≤ 4 * (B * X ^ σ) * (LM * (2 * LT) + LM * LT + LM * LT) := by
        have hBX : 0 ≤ B * X ^ σ := mul_nonneg hB hXσ
        have hLMLT : LM ≤ LM * LT := le_mul_of_one_le_right (by linarith) hLT1
        have h1LT : 1 ≤ LM * LT := by nlinarith
        have : LM * Real.log (2 * T + 1) ≤ LM * (2 * LT) :=
          mul_le_mul_of_nonneg_left hlog2T (by linarith)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 16 * B * X ^ σ * LM * LT := by ring
    _ ≤ 20 * B * X ^ σ * LM * LT := by
        have : 0 ≤ B * X ^ σ * LM * LT := by
          have := mul_nonneg hB hXσ
          have h3 : 0 ≤ LM := by linarith
          have h4 : 0 ≤ LT := by linarith
          positivity
        nlinarith

end ErdosGRH
end

-- ErdosGRH.Bridge.Kernel
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Size and regularity of the difference kernel

`K(s) = (1/(h s)) ∫_x^{x+h} u^s du`, so `‖K(s)‖ ≤ (x+h)^σ / ‖s‖` (good for `|t| ≤ (x+h)/h`), and
directly `‖K(s)‖ ≤ 2 (x+h)^{σ+1} / (h ‖s‖²)` (good for large `|t|`).
-/

noncomputable section

open Complex

namespace ErdosGRH

theorem kernel_eq_integral {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    kernel x h s = (1 / ((h : ℂ) * s)) * ∫ u in x..(x + h), (u : ℂ) ^ s := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [integral_cpow (Or.inl (by linarith)), kernel]
  field_simp

theorem norm_kernel_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ (x + h) ^ s.re / ‖s‖ := by
  rw [kernel_eq_integral hx hh hs]
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hbound : ∀ u ∈ Set.uIoc x (x + h), ‖(u : ℂ) ^ s‖ ≤ (x + h) ^ s.re := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
    exact Real.rpow_le_rpow (by linarith [hu.1]) hu.2 hs.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs : |x + h - x| = h := by rw [add_sub_cancel_left, abs_of_pos hh]
  rw [habs] at hint
  rw [norm_mul]
  have h1 : ‖1 / ((h : ℂ) * s)‖ = 1 / (h * ‖s‖) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  rw [h1]
  calc 1 / (h * ‖s‖) * ‖∫ u in x..(x + h), (u : ℂ) ^ s‖
      ≤ 1 / (h * ‖s‖) * ((x + h) ^ s.re * h) := by gcongr
    _ = (x + h) ^ s.re / ‖s‖ := by field_simp

theorem norm_kernel_le' {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ 2 * (x + h) ^ (s.re + 1) / (h * ‖s‖ ^ 2) := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hs1 : ‖s‖ ≤ ‖s + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith
  have hnum : ‖((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖ ≤ 2 * (x + h) ^ (s.re + 1) := by
    have e1 : ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ = (x + h) ^ (s.re + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp
    have e2 : ‖(x : ℂ) ^ (s + 1)‖ = x ^ (s.re + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp
    have e3 : x ^ (s.re + 1) ≤ (x + h) ^ (s.re + 1) :=
      Real.rpow_le_rpow hx.le (by linarith) (by linarith)
    calc _ ≤ ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
      _ ≤ 2 * (x + h) ^ (s.re + 1) := by rw [e1, e2]; linarith
  have hden : h * ‖s‖ ^ 2 ≤ ‖(h : ℂ) * s * (s + 1)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, sq, ← mul_assoc]
    gcongr
  rw [kernel, norm_div]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

theorem differentiableAt_kernel {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (kernel x h) s := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hxh : ((x + h : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h₁ : DifferentiableAt ℂ (fun z : ℂ => ((x + h : ℝ) : ℂ) ^ (z + 1)) s :=
    (differentiableAt_id.add_const 1).const_cpow (Or.inl hxh)
  have h₂ : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s :=
    (differentiableAt_id.add_const 1).const_cpow (Or.inl hx0)
  have hd : DifferentiableAt ℂ (fun z : ℂ => (h : ℂ) * z * (z + 1)) s := by fun_prop
  exact (h₁.sub h₂).div hd (mul_ne_zero (mul_ne_zero hh0 hs0) hs1)

end ErdosGRH
end

-- ErdosGRH.Bridge.ContourShift
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Moving a vertical line integral across a strip with no poles

Rectangle `[σ₁, σ₂] × [-T, T]` (Cauchy–Goursat), then `T → ∞`: the horizontal sides are at most
`(σ₂ - σ₁) g(±T) → 0`, the vertical sides converge to the full-line integrals. No residues: the
pole of the principal character is handled on `re s = 2` (`MainTerm.lean`).
-/

noncomputable section

open Complex MeasureTheory Filter Topology

namespace ErdosGRH

theorem integral_vertical_eq_of_strip {Φ : ℂ → ℂ} {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (hΦ : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → DifferentiableAt ℂ Φ s)
    {g : ℝ → ℝ} (hg : Integrable g) (hg0 : Tendsto g (cocompact ℝ) (𝓝 0))
    (hbound : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖Φ s‖ ≤ g s.im) :
    ∫ t : ℝ, Φ (σ₁ + t * I) = ∫ t : ℝ, Φ (σ₂ + t * I) := by
  have hvert : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → Integrable (fun t : ℝ ↦ Φ (σ + t * I)) := by
    intro σ h1 h2
    have hcont : Continuous (fun t : ℝ ↦ Φ (σ + t * I)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hre : ((σ : ℂ) + t * I).re = σ := by simp
      have hd := hΦ (σ + t * I) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
      have hc : ContinuousAt (fun t : ℝ ↦ (σ : ℂ) + t * I) t := by fun_prop
      exact hd.continuousAt.comp_of_eq hc rfl
    refine hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
    have hre : ((σ : ℂ) + t * I).re = σ := by simp
    have him : ((σ : ℂ) + t * I).im = t := by simp
    have := hbound (σ + t * I) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
    rwa [him] at this
  have hrect : ∀ T : ℝ, (∫ x : ℝ in σ₁..σ₂, Φ (x + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in σ₁..σ₂, Φ (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, Φ (σ₂ + y * I)) - I • (∫ y : ℝ in (-T)..T, Φ (σ₁ + y * I)) = 0 := by
    intro T
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ ⟨σ₁, -T⟩ ⟨σ₂, T⟩ ?_
    · exact h
    · intro s hs
      rw [Complex.mem_reProdIm] at hs
      have h1 := hs.1
      rw [Set.uIcc_of_le hσ] at h1
      exact (hΦ s h1.1 h1.2).differentiableWithinAt
  have hlim_v1 : Tendsto (fun T : ℝ ↦ ∫ y : ℝ in (-T)..T, Φ (σ₁ + y * I)) atTop
      (𝓝 (∫ t : ℝ, Φ (σ₁ + t * I))) :=
    intervalIntegral_tendsto_integral (hvert σ₁ le_rfl hσ) tendsto_neg_atTop_atBot tendsto_id
  have hlim_v2 : Tendsto (fun T : ℝ ↦ ∫ y : ℝ in (-T)..T, Φ (σ₂ + y * I)) atTop
      (𝓝 (∫ t : ℝ, Φ (σ₂ + t * I))) :=
    intervalIntegral_tendsto_integral (hvert σ₂ hσ le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have hhor : ∀ T : ℝ, ‖∫ x : ℝ in σ₁..σ₂, Φ (x + (T : ℂ) * I)‖ ≤ g T * |σ₂ - σ₁| := by
    intro T
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hσ] at hx
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have him : ((x : ℂ) + T * I).im = T := by simp
    have := hbound (x + T * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2)
    rwa [him] at this
  have hgtop : Tendsto g atTop (𝓝 0) := hg0.mono_left atTop_le_cocompact
  have hgbot : Tendsto (fun T : ℝ ↦ g (-T)) atTop (𝓝 0) :=
    (hg0.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  have hlim_h1 : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in σ₁..σ₂, Φ (x + ((-T : ℝ) : ℂ) * I)) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm (fun T ↦ hhor (-T))
    simpa using hgbot.mul_const |σ₂ - σ₁|
  have hlim_h2 : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in σ₁..σ₂, Φ (x + (T : ℂ) * I)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun T ↦ hhor T)
    simpa using hgtop.mul_const |σ₂ - σ₁|
  have hlim := ((hlim_h1.sub hlim_h2).add (hlim_v2.const_smul I)).sub (hlim_v1.const_smul I)
  have hzero : Tendsto (fun T : ℝ ↦ (∫ x : ℝ in σ₁..σ₂, Φ (x + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in σ₁..σ₂, Φ (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, Φ (σ₂ + y * I)) - I • (∫ y : ℝ in (-T)..T, Φ (σ₁ + y * I)))
      atTop (𝓝 0) := by
    simp only [hrect]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hzero
  rw [sub_zero, zero_add, sub_eq_zero, smul_eq_mul, smul_eq_mul] at heq
  exact (mul_left_cancel₀ I_ne_zero heq).symm

end ErdosGRH
end

-- ErdosGRH.Bridge.LogDeriv
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Log-derivative bounds on `re s ≥ 1/2 + δ` (Borel–Carathéodory + Cauchy, no zero counting)

Centre `c = 2 + it`, radius `R = 3/2 - δ/2` (the ball stays in `re > 1/2 + δ/2`), point
`w = σ + it` with `1/2 + δ ≤ σ ≤ 2`, Cauchy radius `ε = δ/4`. With `g` the holomorphic log of `E`
normalised by `g c = 0`, `re g ≤ A := log (4M(|t|+5)²) ≤ 3 log(M(|t|+5))` on the ball, and
`norm_logDeriv_le_of_ball` gives `‖E'/E (w)‖ ≤ 2A·(3/2)/((δ/4)(δ/4)) = 48A/δ² ≤ 144 log(M(|t|+5))/δ²`.
Constants may be loosened freely; downstream only needs some absolute constant.
-/

noncomputable section

open Complex

namespace ErdosGRH

/-- Borel–Carathéodory at an arbitrary centre (Mathlib's is centred at `0`). -/
theorem borelCaratheodory_center {g : ℂ → ℂ} {c z : ℂ} {R A : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (hre : ∀ w ∈ Metric.ball c R, (g w).re ≤ A) (hc : g c = 0) (hz : z ∈ Metric.ball c R) :
    ‖g z‖ ≤ 2 * A * ‖z - c‖ / (R - ‖z - c‖) := by
  have hmaps : Set.MapsTo (fun w ↦ w + c) (Metric.ball 0 R) (Metric.ball c R) := by
    intro w hw
    rw [mem_ball_iff_norm] at hw ⊢
    simpa using hw
  have hd : DifferentiableOn ℂ (fun w ↦ g (w + c)) (Metric.ball 0 R) :=
    hg.comp (differentiableOn_id.add_const c) hmaps
  have h1 : Set.MapsTo (fun w ↦ g (w + c)) (Metric.ball 0 R) {z | z.re ≤ A} :=
    fun w hw ↦ hre _ (hmaps hw)
  have hz' : z - c ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa using hz
  have h := Complex.borelCaratheodory_zero hA hd h1 hR hz' (by simpa using hc)
  simpa only [sub_add_cancel] using h

/-- Log-derivative bound in a zero-free disc, from an upper bound on `log |f|`. -/
theorem norm_logDeriv_le_of_ball {f : ℂ → ℂ} {c w : ℂ} {R ε A : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hf0 : ∀ z ∈ Metric.ball c R, f z ≠ 0)
    (hle : ∀ z ∈ Metric.ball c R, Real.log ‖f z‖ - Real.log ‖f c‖ ≤ A)
    (hw : ‖w - c‖ + ε < R) :
    ‖logDeriv f w‖ ≤ 2 * A * (‖w - c‖ + ε) / ((R - (‖w - c‖ + ε)) * ε) := by
  have hwc0 := norm_nonneg (w - c)
  have hR : 0 < R := by linarith
  have hcB : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hwB : w ∈ Metric.ball c R := by
    rw [mem_ball_iff_norm]
    linarith
  obtain ⟨g, hgd, hgc, hg⟩ := exists_log_of_ne_zero_on_ball hf hf0
  have hfc : f c ≠ 0 := hf0 c hcB
  have hre : ∀ z ∈ Metric.ball c R, (g z).re ≤ A := by
    intro z hz
    have h1 := (hg z hz).1
    have hnorm : ‖f z‖ = ‖f c‖ * Real.exp (g z).re := by
      rw [h1, norm_mul, Complex.norm_exp]
    have hlog : Real.log ‖f z‖ = Real.log ‖f c‖ + (g z).re := by
      rw [hnorm, Real.log_mul (norm_ne_zero_iff.2 hfc) (Real.exp_pos _).ne', Real.log_exp]
    linarith [hle z hz]
  have hclosed : Metric.closedBall w ε ⊆ Metric.ball c R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_iff_norm]
    calc ‖z - c‖ = ‖z - w + (w - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
      _ < R := by linarith
  have hpos : 0 < R - (‖w - c‖ + ε) := by linarith
  have hsphere : ∀ z ∈ Metric.sphere w ε,
      ‖g z‖ ≤ 2 * A * (‖w - c‖ + ε) / (R - (‖w - c‖ + ε)) := by
    intro z hz
    have hzB : z ∈ Metric.ball c R := hclosed (Metric.sphere_subset_closedBall hz)
    have hBC := borelCaratheodory_center hA hR hgd hre hgc hzB
    have hzc : ‖z - c‖ ≤ ‖w - c‖ + ε := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      calc ‖z - c‖ = ‖z - w + (w - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
        _ = ‖w - c‖ + ε := by rw [hz]; ring
    calc ‖g z‖ ≤ 2 * A * ‖z - c‖ / (R - ‖z - c‖) := hBC
      _ ≤ 2 * A * (‖w - c‖ + ε) / (R - (‖w - c‖ + ε)) := by
        apply div_le_div₀ (by nlinarith) _ hpos (by linarith)
        exact mul_le_mul_of_nonneg_left hzc (by linarith)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε
    (hgd.diffContOnCl_ball hclosed) hsphere
  rw [← (hg w hwB).2]
  calc ‖deriv g w‖ ≤ 2 * A * (‖w - c‖ + ε) / (R - (‖w - c‖ + ε)) / ε := hcauchy
    _ = 2 * A * (‖w - c‖ + ε) / ((R - (‖w - c‖ + ε)) * ε) := by rw [div_div]

variable {a : ℕ → ℂ} {E : ℂ → ℂ} {ρ : ℂ} {M : ℝ}

/-- `logDeriv E` is holomorphic on `re s > 1/2` (needs `ne_zero`, i.e. GRH). -/
theorem BridgeInput.differentiableAt_logDeriv (hI : BridgeInput a E ρ M) {s : ℂ}
    (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (logDeriv E) s := by
  have hd : DifferentiableAt ℂ (deriv E) s :=
    (hI.differentiable.differentiableOn.deriv isOpen_univ).differentiableAt Filter.univ_mem
  exact hd.div (hI.differentiable s) (hI.ne_zero s hs)

/-- The strip bound, uniform in everything except `δ` and `log M`. -/
theorem BridgeInput.norm_logDeriv_le (hI : BridgeInput a E ρ M) {δ σ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    ‖logDeriv E (σ + t * I)‖ ≤ 144 / δ ^ 2 * Real.log (M * (|t| + 5)) := by
  have hM := hI.one_le_M
  have ht0 := abs_nonneg t
  set u : ℝ := |t| + 5 with hu
  have hu5 : (5 : ℝ) ≤ u := by rw [hu]; linarith
  have hMu : (5 : ℝ) ≤ M * u := by nlinarith
  set L : ℝ := Real.log (M * u) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  set c : ℂ := 2 + t * I with hc
  set R : ℝ := 3 / 2 - δ / 2 with hR
  have hwc : (σ + t * I : ℂ) - c = ((σ - 2 : ℝ) : ℂ) := by
    rw [hc]; push_cast; ring
  have hnwc : ‖(σ + t * I : ℂ) - c‖ = 2 - σ := by
    rw [hwc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hball_re : ∀ z ∈ Metric.ball c R, 1 / 2 < z.re := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    have h2 : (z - c).re = z.re - 2 := by rw [hc]; simp
    rw [h2] at h1
    have h3 := neg_abs_le (z.re - 2)
    linarith
  have hball_norm : ∀ z ∈ Metric.ball c R, 1 + ‖z‖ ≤ u := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    have hcn : ‖c‖ ≤ 2 + |t| := by
      calc ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := by rw [hc]; exact norm_add_le _ _
        _ = 2 + |t| := by simp
    have hz2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
      calc ‖z‖ = ‖c + (z - c)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
    rw [hu]
    linarith
  have hEc : 1 / 4 ≤ ‖E c‖ := hI.lower t
  have hle : ∀ z ∈ Metric.ball c R, Real.log ‖E z‖ - Real.log ‖E c‖ ≤ 3 * L := by
    intro z hz
    have hz0 : E z ≠ 0 := hI.ne_zero z (hball_re z hz)
    have hgrowth : ‖E z‖ ≤ M * u ^ 2 := by
      have hg := hI.growth z (le_of_lt (hball_re z hz))
      have h2 : (1 + ‖z‖) ^ 2 ≤ u ^ 2 := by
        have := hball_norm z hz
        nlinarith [norm_nonneg z]
      calc ‖E z‖ ≤ M * (1 + ‖z‖) ^ 2 := hg
        _ ≤ M * u ^ 2 := by gcongr
    have hlog1 : Real.log ‖E z‖ ≤ Real.log (M * u ^ 2) :=
      Real.log_le_log (norm_pos_iff.2 hz0) hgrowth
    have hlog2 : Real.log (1 / 4) ≤ Real.log ‖E c‖ := Real.log_le_log (by norm_num) hEc
    have hMu2 : 0 < M * u ^ 2 := by positivity
    have hkey : M * u ^ 2 / (1 / 4) ≤ (M * u) ^ 3 := by
      have h4 : 4 ≤ M ^ 2 * u := by nlinarith
      have h5 : 0 ≤ M * u ^ 2 := by positivity
      nlinarith
    have hlog3 : Real.log (M * u ^ 2) - Real.log (1 / 4) ≤ 3 * L := by
      rw [← Real.log_div hMu2.ne' (by norm_num)]
      calc Real.log (M * u ^ 2 / (1 / 4)) ≤ Real.log ((M * u) ^ 3) :=
            Real.log_le_log (by positivity) hkey
        _ = 3 * L := by rw [Real.log_pow, hL]; norm_num
    linarith
  have hR0 : ‖(σ + t * I : ℂ) - c‖ + δ / 4 < R := by rw [hnwc, hR]; linarith
  have hmain := norm_logDeriv_le_of_ball (f := E) (c := c) (w := σ + t * I) (R := R)
    (ε := δ / 4) (A := 3 * L) (by positivity) (by positivity)
    hI.differentiable.differentiableOn (fun z hz ↦ hI.ne_zero z (hball_re z hz)) hle hR0
  rw [hnwc] at hmain
  have hr0 : 2 - σ + δ / 4 ≤ 3 / 2 := by linarith
  have hgap : δ / 4 ≤ R - (2 - σ + δ / 4) := by rw [hR]; linarith
  calc ‖logDeriv E (σ + t * I)‖
      ≤ 2 * (3 * L) * (2 - σ + δ / 4) / ((R - (2 - σ + δ / 4)) * (δ / 4)) := hmain
    _ ≤ 2 * (3 * L) * (3 / 2) / ((δ / 4) * (δ / 4)) := by
        apply div_le_div₀ (by positivity) _ (by positivity) _
        · exact mul_le_mul_of_nonneg_left hr0 (by positivity)
        · exact mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = 144 / δ ^ 2 * L := by field_simp; ring

end ErdosGRH
end

-- ErdosGRH.Bridge.MainTerm
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# The pole term, computed on `re s = 2` (no residue theorem)

`1/(s-1) = ∫₁^∞ u^{-s} du` for `re s > 1`, so by Fubini and `perron_kernel_scaled`,
`(1/2π) ∫ y^{s+1} / ((s-1)s(s+1)) dt = ∫₁^∞ (y-u)₊ du = (y-1)²/2` for `y ≥ 1`.
Differencing gives the main term `x - 1 + h/2`. Only the holomorphic part `-logDeriv E · K` is
moved to the left, so the contour shift crosses no pole.
-/

noncomputable section

open Complex MeasureTheory

namespace ErdosGRH

theorem one_div_sub_one_eq_integral {s : ℂ} (hs : 1 < s.re) :
    1 / (s - 1) = ∫ u : ℝ in Set.Ioi 1, (u : ℂ) ^ (-s) := by
  have h_exp : (-s).re < -1 := by simpa using hs
  rw [integral_Ioi_cpow_of_lt h_exp one_pos, ofReal_one, one_cpow]
  have hs1 : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hs2 : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  field_simp
  ring

/-- `∫₁^∞ (y - u)₊ du = (y - 1)²/2`. -/
theorem integral_Ioi_max_sub {y : ℝ} (hy : 1 ≤ y) :
    ∫ u : ℝ in Set.Ioi 1, max (y - u) 0 = (y - 1) ^ 2 / 2 := by
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 y ∪ Set.Ioi y := (Set.Ioc_union_Ioi_eq_Ioi hy).symm
  have hcont : Continuous (fun u : ℝ ↦ max (y - u) 0) := by fun_prop
  have hint1 : IntegrableOn (fun u : ℝ ↦ max (y - u) 0) (Set.Ioc 1 y) :=
    (hcont.integrableOn_Icc (a := 1) (b := y)).mono_set Set.Ioc_subset_Icc_self
  have hzero : ∀ u ∈ Set.Ioi y, max (y - u) 0 = 0 := fun u hu ↦
    max_eq_right (by linarith [Set.mem_Ioi.1 hu])
  have hint2 : IntegrableOn (fun u : ℝ ↦ max (y - u) 0) (Set.Ioi y) :=
    (integrableOn_zero).congr_fun (fun u hu ↦ (hzero u hu).symm) measurableSet_Ioi
  rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hint1 hint2,
    setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, add_zero,
    ← intervalIntegral.integral_of_le hy]
  have hcongr : ∫ u in (1 : ℝ)..y, max (y - u) 0 = ∫ u in (1 : ℝ)..y, (y - u) := by
    refine intervalIntegral.integral_congr (fun u hu ↦ ?_)
    rw [Set.uIcc_of_le hy] at hu
    exact max_eq_left (by linarith [hu.2])
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp
  ring

theorem norm_sub_one_ge {σ t : ℝ} (hσ : 2 ≤ σ) : 1 ≤ ‖(σ : ℂ) + t * I - 1‖ := by
  calc (1 : ℝ) ≤ |((σ : ℂ) + t * I - 1).re| := by
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, one_re]
        rw [abs_of_pos (by linarith)]
        linarith
    _ ≤ ‖(σ : ℂ) + t * I - 1‖ := Complex.abs_re_le_norm _

theorem sub_one_mul_ne_zero {σ t : ℝ} (hσ : 1 < σ) :
    ((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1) ≠ 0 := by
  rw [mul_assoc]
  refine mul_ne_zero ?_ (mul_add_one_ne_zero (by linarith))
  exact ne_zero_of_re_pos (by simp; linarith)

/-- The pole-term integrand is integrable on `re s = σ > 1`. -/
theorem integrable_main_term {y σ : ℝ} (hy : 0 < y) (hσ : 2 ≤ σ) :
    Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hσ0 : 0 < σ := by linarith
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  refine ((integrable_inv_norm_mul hσ0).const_mul (y ^ (σ + 1))).mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + t * I + 1).const_cpow
      (Or.inl hy0)).div (by fun_prop) (fun t ↦ sub_one_mul_ne_zero (by linarith))
      |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ↦ ?_)
    rw [norm_div, norm_cpow_line hy, mul_assoc, norm_mul]
    have h1 := norm_sub_one_ge (t := t) hσ
    have hpos : 0 < ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ :=
      norm_pos_iff.2 (mul_add_one_ne_zero hσ0)
    have hy1 : 0 < y ^ (σ + 1) := by positivity
    calc y ^ (σ + 1) / (‖(σ : ℂ) + t * I - 1‖ * ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖)
        ≤ y ^ (σ + 1) / (1 * ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by
          gcongr
      _ = y ^ (σ + 1) * (1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by ring

theorem main_term_integral_of_one_lt {y σ : ℝ} (hy : 1 ≤ y) (hσ : 1 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      (((y - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have hσ0 : 0 < σ := by linarith
  have hy0 : 0 < y := by linarith
  set H : ℝ → ℝ → ℂ := fun t u ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (u : ℂ) ^ (-((σ : ℂ) + t * I)) /
    (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) with hH
  -- step 1: the pole factor as an integral
  have hstep1 : ∀ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      ∫ u : ℝ in Set.Ioi 1, H t u := by
    intro t
    have hre : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
    have h1 := one_div_sub_one_eq_integral hre
    have hfun : (fun u : ℝ ↦ H t u) = fun u : ℝ ↦ ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) * (u : ℂ) ^ (-((σ : ℂ) + t * I)) := by
      ext u
      simp only [H]
      ring
    rw [hfun, integral_const_mul, ← h1]
    have hne := sub_one_mul_ne_zero (t := t) hσ
    have hne1 : (σ : ℂ) + t * I - 1 ≠ 0 := by
      intro h; apply hne; rw [h]; ring
    have hne2 := mul_add_one_ne_zero (t := t) hσ0
    field_simp
  -- step 2: Fubini
  have hmeas : Measurable (Function.uncurry H) := by
    simp only [H, Function.uncurry_def]
    fun_prop
  have hint : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Set.Ioi 1))) := by
    have hg := (integrable_inv_norm_mul hσ0).const_mul (y ^ (σ + 1))
    have hu : IntegrableOn (fun u : ℝ ↦ u ^ (-σ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hu).mono' hmeas.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · refine Filter.Eventually.of_forall (fun t ↦ ?_)
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun u hu ↦ ?_))
      have hu0 : 0 < u := lt_trans one_pos hu
      simp only [Function.uncurry_apply_pair, H]
      rw [norm_div, norm_mul, norm_cpow_line hy0, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      ring_nf
      exact le_rfl
    · exact (measurableSet_le (by fun_prop) (by fun_prop))
  have hswap := integral_integral_swap hint
  -- step 3: the inner integral is the Perron kernel
  have hinner : ∀ u ∈ Set.Ioi (1 : ℝ), ∫ t : ℝ, H t u =
      ((2 * Real.pi : ℝ) : ℂ) * ((max (y - u) 0 : ℝ) : ℂ) := by
    intro u hu
    have hu0 : 0 < u := lt_trans one_pos hu
    have hG := perron_kernel_scaled hy0 hu0 hσ0
    rw [← hG, Complex.real_smul, ← mul_assoc, ← ofReal_mul]
    have hpi : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp
    rw [hpi, ofReal_one, one_mul]
  calc (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
      = (1 / (2 * Real.pi)) • ∫ t : ℝ, ∫ u : ℝ in Set.Ioi 1, H t u := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hstep1)]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ in Set.Ioi 1, ∫ t : ℝ, H t u := by rw [hswap]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ in Set.Ioi 1,
          ((2 * Real.pi : ℝ) : ℂ) * ((max (y - u) 0 : ℝ) : ℂ) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    _ = (((y - 1) ^ 2 / 2 : ℝ) : ℂ) := by
        rw [integral_const_mul, integral_complex_ofReal, integral_Ioi_max_sub hy, Complex.real_smul,
          ← mul_assoc, ← ofReal_mul, ← ofReal_mul]
        congr 1
        field_simp

theorem main_term_integral {y : ℝ} (hy : 1 ≤ y) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) =
      (((y - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have h := main_term_integral_of_one_lt hy (σ := 2) one_lt_two
  simpa using h

/-- `(1/h)((x+h-1)²/2 - (x-1)²/2) = x - 1 + h/2`. -/
theorem main_term_kernel {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1) =
      ((x - 1 + h / 2 : ℝ) : ℂ) := by
  have hint : ∀ {y : ℝ}, 0 < y → Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((2 : ℂ) + t * I + 1) /
      (((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) := by
    intro y hy
    have h := integrable_main_term hy (σ := 2) le_rfl
    simpa using h
  have hxh : 1 ≤ x + h := by linarith
  have hpt : ∀ t : ℝ, kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1) =
      (1 / (h : ℂ)) * ((((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) -
        ((x : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
    intro t
    have hne : ((2 : ℂ) + t * I - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1) ≠ 0 := by
      have h := sub_one_mul_ne_zero (σ := 2) (t := t) one_lt_two
      simpa using h
    have hne1 : (2 : ℂ) + t * I - 1 ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hne2 : (2 : ℂ) + t * I ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hne3 : (2 : ℂ) + t * I + 1 ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
    rw [kernel]
    field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_sub (hint (by linarith)) (hint (by linarith)), ← mul_smul_comm, smul_sub,
    main_term_integral hxh, main_term_integral hx]
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  push_cast
  field_simp
  ring

end ErdosGRH
end

-- ErdosGRH.Bridge.EntireL
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# `entireL`: entire, nonvanishing on `re s ≥ 1`, and `-L'/L` as a Dirichlet series

Contains modified code from grh `src/Lib/Analytic/EntireLFunction.lean` (lsernau/grh-lean
@ 72fead1, Copyright 2026 Anthropic, PBC, Apache-2.0; the readable edition has the same
version v4.35.0 / Mathlib 56a00585 pin). Changes: namespace `New` → `ErdosGRH`, `entireL` restated
in `ErdosGRH.Bridge.Defs`, `analyticAt_entireL` replaced by `differentiable_entireL`,
names qualified.
-/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- Source: grh `EntireLFunction.lean:124` (`New.analyticAt_entireL`). -/
theorem differentiable_entireL : Differentiable ℂ (entireL χ) := by
  rw [entireL]
  split_ifs with hχ
  exacts [DirichletCharacter.differentiable_LFunctionTrivChar₁ N,
    DirichletCharacter.differentiable_LFunction hχ]

/-- Source: grh `EntireLFunction.lean:131` (`New.entireL_ne_zero`). -/
theorem entireL_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs_ne := eq_or_ne s 1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne]
      exact mul_ne_zero (sub_ne_zero.2 hs_ne)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- `∑ χ(n) Λ(n) n^{-s} = 1_{χ = 1}/(s - 1) - (entireL χ)'/(entireL χ)` for `re s > 1`.
Source: grh `EntireLFunction.lean:143` (`New.LSeriesHasSum_mul_vonMangoldt`). -/
theorem LSeriesHasSum_mul_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * (Λ n : ℂ)) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_series : LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ)) s =
      -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs_ne) hs.le
  rw [h_series, entireL, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [ite_eq_left rfl, ite_eq_left rfl,
      DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne,
      DirichletCharacter.LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs_ne]
    ring
  · simp [hχ, neg_div]

end ErdosGRH
end

-- ErdosGRH.Bridge.Sandwich
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Monotonicity sandwich (no integrals of step functions)

For `b ≥ 0`: `(ψ₁(x+h) - ψ₁(x))/h = ∑ b n · ((x+h-n)₊ - (x-n)₊)/h`, and each weight lies in
`[0, 1]`, equal to `1` for `n ≤ x` and `0` for `n > x + h`. So
`psiR b x ≤ (psi1R b (x+h) - psi1R b x)/h ≤ psiR b (x+h)`. Elementary.
-/

noncomputable section

namespace ErdosGRH

/-- The increment of `ψ₁` splits into the full weight `h` on `n ≤ x` and truncated weights on
`x < n ≤ x + h`. -/
theorem psi1R_add_sub_eq (b : ℕ → ℝ) {x h : ℝ} (hh : 0 ≤ h) :
    psi1R b (x + h) - psi1R b x = h * psiR b x +
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n * (x + h - n) := by
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))
  unfold psi1R psiR
  rw [← Finset.sum_sdiff hsub, Finset.mul_sum]
  have : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * (x + h - n) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * (x - n) + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h * b n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ ↦ by ring)
  rw [this]
  ring

/-- Bounds on the truncated weights: `0 ≤ x + h - n ≤ h` for `x < n ≤ x + h`. -/
theorem mem_sdiff_bounds {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊) :
    0 ≤ x + h - n ∧ x + h - n ≤ h := by
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
  have hle : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).1 hn2
  have hlt : x < n := by
    have : ⌊x⌋₊ < n := by
      by_contra hcon
      exact hn3 ⟨hn1, not_lt.1 hcon⟩
    exact (Nat.floor_lt hx).1 this
  constructor <;> linarith

theorem psiR_le_psi1R_diff {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    psiR b x ≤ (psi1R b (x + h) - psi1R b x) / h := by
  rw [le_div_iff₀ hh, psi1R_add_sub_eq b hh.le]
  have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n * (x + h - n) :=
    Finset.sum_nonneg (fun n hn ↦ mul_nonneg (hb n) (mem_sdiff_bounds hx hh.le hn).1)
  linarith

theorem psi1R_diff_le_psiR {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    (psi1R b (x + h) - psi1R b x) / h ≤ psiR b (x + h) := by
  rw [div_le_iff₀ hh, psi1R_add_sub_eq b hh.le]
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))
  have hsplit : psiR b (x + h) = psiR b x +
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n := by
    unfold psiR
    rw [← Finset.sum_sdiff hsub]
    ring
  have hle : ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n * (x + h - n) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊, b n * h :=
    Finset.sum_le_sum (fun n hn ↦ mul_le_mul_of_nonneg_left
      (mem_sdiff_bounds hx hh.le hn).2 (hb n))
  rw [hsplit, add_mul, Finset.sum_mul]
  linarith

theorem psi1_ofReal (b : ℕ → ℝ) (y : ℝ) : psi1 (fun n ↦ (b n : ℂ)) y = (psi1R b y : ℂ) := by
  simp [psi1, psi1R]

end ErdosGRH
end
