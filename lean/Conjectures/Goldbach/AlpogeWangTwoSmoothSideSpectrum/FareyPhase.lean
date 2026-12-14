import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- FareyPhase -/
section SourceFareyPhase

-- Adapted for v4.36 from Yafu Wang, goldbach-endpoint-29-225, 0072732, Apache 2.0.

-- Adapted from GoldbachT12/Core.lean from Wang
section
/-! Shared Fourier, Farey, and additive-energy definitions. -/

open scoped BigOperators

namespace GoldbachT12

abbrev Torus := UnitAddCircle

noncomputable abbrev haar : MeasureTheory.Measure Torus := AddCircle.haarAddCircle

noncomputable def logScale (X : ℝ) : ℝ := 1 + Real.log (2 * X)

/-- The character `α ↦ exp(2π i n α)` on `ℝ/ℤ`. -/
noncomputable def phase (n : ℤ) (α : Torus) : ℂ := fourier n α

theorem norm_phase (n : ℤ) (α : Torus) : ‖phase n α‖ = 1 := by
  rw [phase, fourier_apply]
  exact Circle.norm_coe _

theorem phase_add (a b : ℤ) (α : Torus) : phase (a + b) α = phase a α * phase b α :=
  fourier_add

/-- The Fourier polynomial associated to finitely many real coefficients. -/
noncomputable def fourierSum (s : Finset ℤ) (f : ℤ → ℝ) (α : Torus) : ℂ :=
  ∑ n ∈ s, (f n : ℂ) * phase n α

noncomputable def setFourier (A : Finset ℤ) (α : Torus) : ℂ :=
  ∑ n ∈ A, phase n α

structure ProbabilityWeight where
  coeff : ℤ →₀ ℝ
  nonneg : ∀ n, 0 ≤ coeff n
  mass_one : ∑ n ∈ coeff.support, coeff n = 1

namespace ProbabilityWeight

noncomputable def fourier (p : ProbabilityWeight) : Torus → ℂ :=
  fourierSum p.coeff.support p.coeff

noncomputable def squareMass (p : ProbabilityWeight) : ℝ :=
  ∑ n ∈ p.coeff.support, (p.coeff n)^2

/-- An integer interval containing the support with the stated real bound on its span. -/
def HasSpanAtMost (p : ProbabilityWeight) (D : ℝ) : Prop :=
  ∃ m : ℤ, ∀ n ∈ p.coeff.support, m ≤ n ∧ ((n - m : ℤ) : ℝ) ≤ D

end ProbabilityWeight

/-- Measurable chart data common to both choices of Farey arcs. -/
structure FareyChart (X : ℕ) where
  numerator : Torus → ℤ
  denominator : Torus → ℕ
  offset : Torus → ℝ
  numerator_measurable : Measurable numerator
  denominator_measurable : Measurable denominator
  offset_measurable : Measurable offset
  denominator_pos : ∀ α, 0 < denominator α
  denominator_le : ∀ α, denominator α ≤ Nat.sqrt X
  reduced : ∀ α, Nat.Coprime (numerator α).natAbs (denominator α)
  represents : ∀ α, (((numerator α : ℝ) / (denominator α : ℝ) + offset α : ℝ) : Torus) = α

structure WideFareyChart (X : ℕ) extends FareyChart X where
  offset_le : ∀ α, |offset α| ≤ 2 / ((denominator α : ℝ) * Real.sqrt X)

structure NarrowFareyChart (X : ℕ) extends FareyChart X where
  offset_le : ∀ α, |offset α| ≤ 1 / ((denominator α : ℝ) * ((Nat.sqrt X : ℝ) + 1))

noncomputable def FareyChart.height {X : ℕ} (chart : FareyChart X) (α : Torus) : ℝ :=
  (chart.denominator α : ℝ) * (1 + (X : ℝ) * |chart.offset α|)

def S (p : ProbabilityWeight) (σ : ℝ) : Set Torus := {α | σ ≤ ‖p.fourier α‖}

noncomputable def S' {X : ℕ} (p : ProbabilityWeight) (σ ρ : ℝ) (chart : FareyChart X) : Set Torus :=
  S p σ ∩ {α | (X : ℝ) ^ ρ ≤ chart.height α}

def setSpectrum (A : Finset ℤ) (η : ℝ) : Set Torus := {α | η * A.card ≤ ‖setFourier A α‖}

/-- Counts ordered pairs of `k`-tuples in `A` with equal sums. -/
noncomputable def additiveEnergy (k : ℕ) (A : Finset ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun pair : (Fin k → A) × (Fin k → A) ↦
    (∑ i, (pair.1 i : ℤ)) = ∑ i, (pair.2 i : ℤ))).card










end GoldbachT12
end


-- Adapted from GoldbachT12/L15/Fourier.lean from Wang
section
/-! Fourier identities and the geometric-sum bound used in L15. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

theorem continuous_phase (n : ℤ) : Continuous (phase n) := (fourier n).continuous

@[simp] theorem phase_zero (α : Torus) : phase 0 α = 1 := fourier_zero

theorem phase_neg (n : ℤ) (α : Torus) : phase (-n) α = conj (phase n α) := fourier_neg

theorem phase_sub (a b : ℤ) (α : Torus) :
    phase (a - b) α = phase a α * conj (phase b α) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem phase_mul (a b : ℤ) (α : Torus) : phase (a * b) α = phase a (b • α) := by
  simp only [phase, fourier_apply, mul_zsmul]

theorem phase_sub_arg (j : ℤ) (α γ : Torus) :
    phase j (α - γ) = phase j α * conj (phase j γ) := by
  rw [phase, fourier_apply, smul_sub, sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul,
    fourier_neg']
  rfl

theorem integral_phase (n : ℤ) : ∫ α : Torus, phase n α ∂haar = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) (0 : ℤ)
  simpa [fourierCoeff, Pi.single_apply, eq_comm, phase] using h

/-- Expanding a square before grouping its terms by differences. -/
theorem norm_sum_phase_sq {ι : Type*} (A : Finset ι) (c : ι → ℂ) (f : ι → ℤ) (α : Torus) :
    ((‖∑ n ∈ A, c n * phase (f n) α‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ A, ∑ m ∈ A, (c n * conj (c m)) * phase (f n - f m) α := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, map_mul, phase_sub, mul_mul_mul_comm]

set_option maxHeartbeats 1200000 in
theorem integral_sq_fourier (p : ProbabilityWeight) :
    ∫ α : Torus, ‖p.fourier α‖ ^ 2 ∂haar = p.squareMass := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  unfold ProbabilityWeight.fourier fourierSum
  simp_rw [norm_sum_phase_sq, Complex.conj_ofReal]
  have hi (n m : ℤ) : Integrable (fun α : Torus ↦ (p.coeff n : ℂ) * (p.coeff m : ℂ) *
      phase (n - m) α) haar :=
    (continuous_const.mul (continuous_phase (n - m))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun n _ ↦ integrable_finsetSum _ (fun m _ ↦ hi n m))]
  simp only [ProbabilityWeight.squareMass, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ (fun m _ ↦ hi n m)]
  simp only [integral_const_mul, integral_phase, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_eq_single n]
  · simp [pow_two]
  · intro m _ hm
    simp [Ne.symm hm]
  · intro h
    exact (h hn).elim

/-- The sum of the first `N` characters. -/
def dirichletPrefix (N : ℕ) (α : Torus) : ℂ := ∑ j ∈ Finset.range N, phase j α

/-- The sum for the short block `[N,2N)`. -/
def dirichletBlock (N : ℕ) (α : Torus) : ℂ :=
  ∑ j ∈ Finset.range N, phase ((N + j : ℕ) : ℤ) α

theorem norm_dirichletBlock_eq (N : ℕ) (α : Torus) :
    ‖dirichletBlock N α‖ = ‖dirichletPrefix N α‖ := by
  simp only [dirichletBlock, dirichletPrefix, Nat.cast_add, phase_add, ← Finset.mul_sum,
    norm_mul, norm_phase, one_mul]

theorem norm_dirichletBlock_le (N : ℕ) (α : Torus) : ‖dirichletBlock N α‖ ≤ N := by
  rw [norm_dirichletBlock_eq, dirichletPrefix]
  simpa only [norm_phase, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    using norm_sum_le (Finset.range N) (fun j ↦ phase j α)

theorem norm_phase_one_sub_one_ge (α : Torus) : 4 * ‖α‖ ≤ ‖phase 1 α - 1‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective α
  change 4 * ‖(x : Torus)‖ ≤ ‖phase 1 (x : Torus) - 1‖
  let y := x - (round x : ℝ)
  have hy : (y : Torus) = (x : Torus) := by
    rw [show y = x - (round x : ℝ) by rfl, AddCircle.coe_sub]
    have hr : (((round x : ℤ) : ℝ) : Torus) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨round x, by simp [zsmul_eq_mul]⟩
    simp [hr]
  have hn : ‖(x : Torus)‖ = |y| := by
    simp [y, AddCircle.norm_eq]
  have hal : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, ← hn]
    have h := AddCircle.norm_le_half_period (1 : ℝ) (x := (x : Torus)) (by norm_num)
    norm_num at h
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hal
  rw [abs_mul, abs_of_pos Real.pi_pos, div_mul_eq_mul_div,
    show 2 * (Real.pi * |y|) / Real.pi = 2 * |y| by field_simp] at hs
  rw [hn, ← hy, phase, fourier_coe_apply]
  have hc : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (y : ℂ) / (1 : ℝ) =
      Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num :
    (0 : ℝ) < 2), show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  linarith

theorem norm_dirichletBlock_mul_norm_le (N : ℕ) (α : Torus) :
    ‖dirichletBlock N α‖ * ‖α‖ ≤ 1 / 2 := by
  have hp (n : ℕ) : phase n α = phase 1 α ^ n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Nat.cast_succ, phase_add, pow_succ, ih]
  have h := geom_sum_mul (phase 1 α) N
  simp_rw [← hp] at h
  change dirichletPrefix N α * (phase 1 α - 1) = phase N α - 1 at h
  have hn := congrArg (fun z : ℂ ↦ ‖z‖) h
  rw [norm_mul, ← norm_dirichletBlock_eq] at hn
  have hu : ‖phase N α - 1‖ ≤ 2 := by calc
    _ ≤ ‖phase N α‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_phase, norm_one]; norm_num
  have hm := mul_le_mul_of_nonneg_left (norm_phase_one_sub_one_ge α)
    (norm_nonneg (dirichletBlock N α))
  linarith

theorem norm_dirichletBlock_neg (N : ℕ) (α : Torus) :
    ‖dirichletBlock N (-α)‖ = ‖dirichletBlock N α‖ := by
  have h (n : ℤ) : phase n (-α) = conj (phase n α) := by
    rw [← phase_neg, phase, phase, fourier_apply, fourier_apply, smul_neg, neg_smul]
  simp [dirichletBlock, h, ← map_sum]






end
end L15
end GoldbachT12
end

end SourceFareyPhase
