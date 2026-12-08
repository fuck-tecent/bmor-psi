import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.UniformSpace.Uniformizable

section
open MeasureTheory Filter
open scoped FourierTransform SchwartzMap ContDiff
namespace Erdos821.Classical
noncomputable section
open scoped Classical
def L (x: ℝ): ℝ := Real.log x
def e (t: ℝ): ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
def FourierSeparation: Prop :=
  ∀ b : ℕ, ∀ C R : ℝ, 0 < C → 0 < R → ∀ bounds : ℕ → ℝ,
    (∀ j, 0 ≤ bounds j) → ∃ C' K : ℝ, C < C' ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧
      ∀ᶠ x : ℝ in atTop, ∀ F : (Fin b → ℝ) → ℂ,
        ContDiff ℝ ∞ F → Function.support F ⊆ Metric.closedBall 0 R →
        (∀ j y, ‖iteratedFDeriv ℝ j F y‖ ≤ bounds j * L x ^ (C * (j + 1))) →
        ∃ a : (Fin b → ℝ) → ℂ,
          Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ L x ^ K ∧
          (∀ y, F y = ∫ ξ, a ξ * e (∑ i, ξ i * y i)) ∧
          (∫ ξ in {ξ : Fin b → ℝ | L x ^ C' < ‖ξ‖}, ‖a ξ‖) ≤ KA * L x ^ (-A)
private lemma fourier_weighted_pointwise {V: Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (φ : 𝓢(V, ℂ)) (m : ℕ) (ξ : V) :
    ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ ≤
      (2 : ℝ) ^ m *
        ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
          ∫ v : V, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (φ : V → ℂ) v‖ := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (φ.smooth ⊤)
    (fun k j _ _ => φ.integrable_pow_mul_iteratedFDeriv volume k j)
    (k := 0) (n := m) (by simp) (by simp) ξ
  simpa [norm_iteratedFDeriv_zero, ← SchwartzMap.fourier_coe] using h
private lemma integral_derivative_on_ball_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (φ : 𝓢(V, ℂ)) (S B : ℝ) (j : ℕ)
    (hSupport : tsupport (φ : V → ℂ) ⊆ Metric.closedBall 0 S)
    (_hB : 0 ≤ B)
    (hDeriv : ∀ v, ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ ≤ B) :
    (∫ v : V, ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖) ≤
      (volume (Metric.closedBall (0 : V) S)).toReal * B := by
  have hi : Integrable (fun v : V => ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖) := by
    simpa using φ.integrable_pow_mul_iteratedFDeriv volume 0 j
  have he : (∫ v in Metric.closedBall (0 : V) S,
      ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖) =
      ∫ v : V, ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    have hv' : v ∉ Function.support (iteratedFDeriv ℝ j (φ : V → ℂ)) := by
      intro h
      exact hv (hSupport ((support_iteratedFDeriv_subset j) h))
    simpa only [Function.mem_support, not_not, norm_eq_zero] using hv'
  rw [← he]
  calc
    _ ≤ ∫ _v in Metric.closedBall (0 : V) S, B :=
      integral_mono hi.integrableOn
        (integrableOn_const measure_closedBall_lt_top.ne) hDeriv
    _ = (volume (Metric.closedBall (0 : V) S)).toReal * B := by
      simp [measureReal_def, Set.univ_inter]
private lemma fourier_weighted_pointwise_of_deriv
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (φ : 𝓢(V, ℂ)) (S : ℝ) (hSupport : tsupport (φ : V → ℂ) ⊆ Metric.closedBall 0 S)
    (D : ℕ → ℝ) (hDnonneg : ∀ j, 0 ≤ D j)
    (hD : ∀ j v, ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ ≤ D j) (m : ℕ) :
    ∀ ξ : V, ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ ≤
      (2 : ℝ) ^ m * (m + 1 : ℝ) *
        (volume (Metric.closedBall (0 : V) S)).toReal *
          ∑ j ∈ Finset.range (m + 1), D j := by
  intro ξ
  have hpoint := fourier_weighted_pointwise φ m ξ
  have hDsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (m + 1), D j := by
    apply Finset.sum_nonneg
    intro j hj
    exact hDnonneg j
  have hsum :
      (∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
        ∫ v : V, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (φ : V → ℂ) v‖) ≤
      (m + 1 : ℝ) * (volume (Metric.closedBall (0 : V) S)).toReal *
        ∑ j ∈ Finset.range (m + 1), D j := by
    calc
      _ ≤ ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
          (volume (Metric.closedBall (0 : V) S)).toReal * D p.2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_product.mp hp
        have hp₁ : p.1 = 0 := by
          have h := Finset.mem_range.mp hp'.1
          omega
        have hp₂ : p.2 ∈ Finset.range (m + 1) := hp'.2
        rw [hp₁]
        simp only [pow_zero, one_mul]
        exact integral_derivative_on_ball_le φ S (D p.2) p.2 hSupport
          (hDnonneg p.2) (hD p.2)
      _ ≤ ∑ _p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
          (volume (Metric.closedBall (0 : V) S)).toReal *
            (∑ j ∈ Finset.range (m + 1), D j) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_product.mp hp
        have hp₂ : p.2 ∈ Finset.range (m + 1) := hp'.2
        have hsingle : D p.2 ≤ ∑ j ∈ Finset.range (m + 1), D j :=
          Finset.single_le_sum (fun j hj => hDnonneg j) hp₂
        gcongr
      _ = (m + 1 : ℝ) * (volume (Metric.closedBall (0 : V) S)).toReal *
          ∑ j ∈ Finset.range (m + 1), D j := by
        simp [mul_assoc]
  calc
    _ ≤ (2 : ℝ) ^ m *
        (∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
          ∫ v : V, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (φ : V → ℂ) v‖) := hpoint
    _ ≤ (2 : ℝ) ^ m * ((m + 1 : ℝ) *
        (volume (Metric.closedBall (0 : V) S)).toReal *
        ∑ j ∈ Finset.range (m + 1), D j) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring
private lemma fourier_moment_integral_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (φ : 𝓢(V, ℂ)) (q m : ℕ) (hq : Module.finrank ℝ V < q)
    (B₀ Bmq : ℝ)
    (h₀ : ∀ ξ : V, ‖𝓕 φ ξ‖ ≤ B₀)
    (hmq : ∀ ξ : V, ‖ξ‖ ^ (m + q) * ‖𝓕 φ ξ‖ ≤ Bmq) :
    (∫ ξ : V, ‖ξ‖ ^ m * ‖𝓕 φ ξ‖) ≤
      (2 : ℝ) ^ q * (B₀ + Bmq) *
        ∫ ξ : V, (1 + ‖ξ‖) ^ (-(q : ℝ)) := by
  have hweight : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-(q : ℝ))) := by
    apply integrable_one_add_norm
    exact_mod_cast hq
  have hfourier : Integrable (fun ξ : V => ‖ξ‖ ^ m * ‖𝓕 φ ξ‖) := by
    simpa only [SchwartzMap.fourier_coe] using (𝓕 φ).integrable_pow_mul volume m
  calc
    _ ≤ ∫ ξ : V, (2 : ℝ) ^ q * (B₀ + Bmq) * (1 + ‖ξ‖) ^ (-(q : ℝ)) := by
      apply integral_mono hfourier (hweight.const_mul ((2 : ℝ) ^ q * (B₀ + Bmq)))
      intro ξ
      exact pow_mul_le_of_le_of_pow_mul_le (norm_nonneg ξ) (norm_nonneg _)
        (h₀ ξ) (hmq ξ)
    _ = (2 : ℝ) ^ q * (B₀ + Bmq) *
        ∫ ξ : V, (1 + ‖ξ‖) ^ (-(q : ℝ)) := by
      rw [integral_const_mul]
private lemma coordinate_norm_le_euclidean (b: ℕ) (ξ: Fin b → ℝ) :
    ‖ξ‖ ≤ ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin b))‖ := by
  change ((Finset.univ.sup (fun i : Fin b => ‖ξ i‖₊) : NNReal) : ℝ) ≤
    ((‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin b))‖₊ : NNReal) : ℝ)
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i hi
  exact_mod_cast PiLp.norm_apply_le (WithLp.toLp 2 ξ) i
private lemma inner_toLp_coord (b: ℕ) (ξ y: Fin b → ℝ) :
    inner ℝ (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin b)) (WithLp.toLp 2 y) =
      ∑ i, ξ i * y i := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, star_trivial, mul_comm]
private lemma tail_integral_le_moment
    {P V : Type*} [NormedAddCommGroup P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup V]
    {μ : Measure P} {a : P → ℂ} {toV : P → V} (ha : Integrable a μ)
    (m : ℕ) (T : ℝ) (hT : 0 < T)
    (hcoord : ∀ ξ, ‖ξ‖ ≤ ‖toV ξ‖)
    (hmom : Integrable (fun ξ => ‖toV ξ‖ ^ m * ‖a ξ‖) μ) :
    (∫ ξ in {ξ : P | T < ‖ξ‖}, ‖a ξ‖ ∂μ) ≤
      (T ^ m)⁻¹ * ∫ ξ, ‖toV ξ‖ ^ m * ‖a ξ‖ ∂μ := by
  let s : Set P := {ξ : P | T < ‖ξ‖}
  have hs : MeasurableSet s := by
    exact measurableSet_lt measurable_const (continuous_norm.measurable)
  have hInv : 0 ≤ (T ^ m)⁻¹ := (inv_nonneg.mpr (pow_nonneg hT.le _))
  have hpoint :
      (fun ξ => ‖a ξ‖) ≤ᵐ[μ.restrict s]
        fun ξ => (T ^ m)⁻¹ * (‖toV ξ‖ ^ m * ‖a ξ‖) := by
    filter_upwards [ae_restrict_mem hs] with ξ hξ
    have hnorm : T ≤ ‖toV ξ‖ := (hξ.trans_le (hcoord ξ)).le
    have hp : T ^ m ≤ ‖toV ξ‖ ^ m := pow_le_pow_left₀ hT.le hnorm m
    have hm : (T ^ m) * ‖a ξ‖ ≤ ‖toV ξ‖ ^ m * ‖a ξ‖ :=
      mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    have hm' : ‖a ξ‖ * T ^ m ≤ ‖toV ξ‖ ^ m * ‖a ξ‖ := by
      simpa [mul_comm] using hm
    have hd : ‖a ξ‖ ≤ (‖toV ξ‖ ^ m * ‖a ξ‖) / (T ^ m) :=
      (le_div_iff₀ (pow_pos hT m)).2 hm'
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hd
  calc
    _ ≤ ∫ ξ in s, (T ^ m)⁻¹ * (‖toV ξ‖ ^ m * ‖a ξ‖) ∂μ := by
      simpa only [s] using
        integral_mono_ae ha.norm.restrict (hmom.const_mul (T ^ m)⁻¹).restrict hpoint
    _ ≤ ∫ ξ, (T ^ m)⁻¹ * (‖toV ξ‖ ^ m * ‖a ξ‖) ∂μ := by
      refine setIntegral_le_integral (s := s) (hmom.const_mul (T ^ m)⁻¹) ?_
      filter_upwards with ξ
      exact mul_nonneg hInv (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    _ = (T ^ m)⁻¹ * ∫ ξ, ‖toV ξ‖ ^ m * ‖a ξ‖ ∂μ := by
      rw [integral_const_mul]
theorem lem_fourier_separation: FourierSeparation := by
  intro b C R hC hR bounds hBounds
  let V := EuclideanSpace ℝ (Fin b)
  let c : V ≃L[ℝ] (Fin b → ℝ) := EuclideanSpace.equiv (Fin b) ℝ
  let cNorm : ℝ := ‖(c : V →L[ℝ] (Fin b → ℝ))‖
  let S : ℝ := R * (‖(c.symm : (Fin b → ℝ) →L[ℝ] V)‖ + 1)
  let q : ℕ := b + 1
  let vol : ℝ := (volume (Metric.closedBall (0 : V) S)).toReal
  let W : ℝ := ∫ ξ : V, (1 + ‖ξ‖) ^ (-(q : ℝ))
  let H (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), bounds j * cNorm ^ j
  let B (n : ℕ) : ℝ := (2 : ℝ) ^ n * (n + 1 : ℝ) * vol * H n
  let M (n : ℕ) : ℝ := (2 : ℝ) ^ q * W * (B 0 + B (n + q))
  let K : ℝ := C * ((q : ℝ) + 1) + 1
  have hqfin : Module.finrank ℝ V < q := by
    simp [V, q]
  have hWint : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-(q : ℝ))) := by
    apply integrable_one_add_norm
    exact_mod_cast hqfin
  have hWnonneg : 0 ≤ W := by
    exact integral_nonneg (fun ξ => by positivity)
  have hvol : 0 ≤ vol := by
    exact ENNReal.toReal_nonneg
  have hS : 0 < S := by
    dsimp [S]
    positivity
  have hHnonneg (n : ℕ) : 0 ≤ H n := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hBounds j) (pow_nonneg (norm_nonneg _) _)
  have hBnonneg (n : ℕ) : 0 ≤ B n := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hvol)
      (hHnonneg n)
  have hMnonneg (n : ℕ) : 0 ≤ M n := by
    dsimp [M]
    exact mul_nonneg (mul_nonneg (by positivity) hWnonneg)
      (add_nonneg (hBnonneg 0) (hBnonneg (n + q)))
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hlarge : ∀ᶠ x : ℝ in atTop, max (M 0 + 1) 1 ≤ L x := by
    apply Filter.eventually_atTop.2
    refine ⟨Real.exp (max (M 0 + 1) 1), ?_⟩
    intro x hx
    dsimp [L]
    calc
      max (M 0 + 1) 1 = Real.log (Real.exp (max (M 0 + 1) 1)) := by rw [Real.log_exp]
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx
  refine ⟨C + 1, K, by linarith, hK, ?_⟩
  intro A hA
  have hdelta : 0 < (C + 1) - C := by norm_num
  obtain ⟨m, hmratio⟩ := exists_nat_gt ((A + C * ((q : ℝ) + 1)) / ((C + 1) - C))
  have hmprod : A + C * ((q : ℝ) + 1) < (m : ℝ) * ((C + 1) - C) := by
    exact (div_lt_iff₀ hdelta).mp hmratio
  have hmcast : ((m + q + 1 : ℕ) : ℝ) = (m : ℝ) + (q : ℝ) + 1 := by norm_cast
  have hExp : C * ((m + q + 1 : ℕ) : ℝ) - (C + 1) * (m : ℝ) ≤ -A := by
    rw [hmcast]
    have heq : C * ((m : ℝ) + (q : ℝ) + 1) - (C + 1) * (m : ℝ) =
        C * ((q : ℝ) + 1) - ((C + 1) - C) * (m : ℝ) := by ring
    rw [heq]
    nlinarith
  let KA : ℝ := M m + 1
  have hKA : 0 < KA := by
    dsimp [KA]
    linarith [hMnonneg m]
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hlarge] with x hxlarge
  have hL : 1 ≤ L x := le_trans (le_max_right (M 0 + 1) 1) hxlarge
  have hMassThreshold : M 0 + 1 ≤ L x := le_trans (le_max_left (M 0 + 1) 1) hxlarge
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  intro F hF hFSupp hFDeriv
  let G : V → ℂ := fun v => F (c v)
  have hGcont : ContDiff ℝ ∞ G := by
    simpa [G, Function.comp_def] using
      hF.comp_continuousLinearMap (g := (c : V →L[ℝ] (Fin b → ℝ)))
  have hGsup : Function.support G ⊆ Metric.closedBall (0 : V) S := by
    intro v hv
    have hFne : F (c v) ≠ 0 := by
      change G v ≠ 0 at hv
      simpa [G] using hv
    have hFmem : c v ∈ Function.support F := by
      simpa only [Function.mem_support] using hFne
    have hFball := hFSupp hFmem
    have hFnorm : ‖c v‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hFball
    have hvnorm : ‖v‖ ≤ ‖(c.symm : (Fin b → ℝ) →L[ℝ] V)‖ * ‖c v‖ := by
      calc
        ‖v‖ = ‖c.symm (c v)‖ := by rw [c.symm_apply_apply]
        _ ≤ ‖(c.symm : (Fin b → ℝ) →L[ℝ] V)‖ * ‖c v‖ :=
          (c.symm : (Fin b → ℝ) →L[ℝ] V).le_opNorm (c v)
    have hbound : ‖v‖ ≤ ‖(c.symm : (Fin b → ℝ) →L[ℝ] V)‖ * R :=
      le_trans hvnorm (mul_le_mul_of_nonneg_left hFnorm (norm_nonneg _))
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    dsimp [S]
    nlinarith [norm_nonneg (c.symm : (Fin b → ℝ) →L[ℝ] V), hR]
  have hGcompact : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) S) hGsup
  have hGts : tsupport G ⊆ Metric.closedBall (0 : V) S := by
    change closure (Function.support G) ⊆ Metric.closedBall (0 : V) S
    exact closure_minimal hGsup Metric.isClosed_closedBall
  let φ : 𝓢(V, ℂ) := hGcompact.toSchwartzMap (hGcont.of_le (by simp))
  let φhat : 𝓢(V, ℂ) := 𝓕 φ
  have hφts : tsupport (φ : V → ℂ) ⊆ Metric.closedBall (0 : V) S := by
    change tsupport G ⊆ Metric.closedBall (0 : V) S
    exact hGts
  let D (j : ℕ) : ℝ := bounds j * (L x) ^ (C * ((j : ℝ) + 1)) * cNorm ^ j
  have hDnonneg (j : ℕ) : 0 ≤ D j := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (hBounds j) (Real.rpow_nonneg (le_trans zero_le_one hL) _))
      (pow_nonneg (norm_nonneg _) _)
  have hDφ (j : ℕ) (v : V) :
      ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ ≤ D j := by
    have hcomp : iteratedFDeriv ℝ j G v =
        (iteratedFDeriv ℝ j F (c v)).compContinuousLinearMap
          (fun _ : Fin j => (c : V →L[ℝ] (Fin b → ℝ))) := by
      simpa [G, Function.comp_def, ContinuousLinearEquiv.coe_coe] using
        (c : V →L[ℝ] (Fin b → ℝ)).iteratedFDeriv_comp_right
          (n := ∞) hF v (by simp)
    calc
      ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ =
          ‖(iteratedFDeriv ℝ j F (c v)).compContinuousLinearMap
            (fun _ : Fin j => (c : V →L[ℝ] (Fin b → ℝ)))‖ := by
              change ‖iteratedFDeriv ℝ j G v‖ = _
              rw [hcomp]
      _ ≤ ‖iteratedFDeriv ℝ j F (c v)‖ *
          ∏ _ : Fin j, ‖(c : V →L[ℝ] (Fin b → ℝ))‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ j F (c v)‖ * cNorm ^ j := by simp [cNorm]
      _ ≤ (bounds j * (L x) ^ (C * ((j : ℝ) + 1))) * cNorm ^ j :=
        mul_le_mul_of_nonneg_right (hFDeriv j (c v)) (pow_nonneg (norm_nonneg _) _)
      _ = D j := rfl
  have hsumD (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), D j) ≤ H n * (L x) ^ (C * ((n : ℝ) + 1)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1),
          (bounds j * cNorm ^ j) * (L x) ^ (C * ((n : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjle : j ≤ n := by
          have hh := Finset.mem_range.mp hj
          omega
        have hexp : C * ((j : ℝ) + 1) ≤ C * ((n : ℝ) + 1) := by
          gcongr
        have hpow := Real.rpow_le_rpow_of_exponent_le hL hexp
        calc
          D j = (bounds j * cNorm ^ j) * (L x) ^ (C * ((j : ℝ) + 1)) := by
            dsimp [D]
            ring
          _ ≤ (bounds j * cNorm ^ j) * (L x) ^ (C * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (hBounds j) (pow_nonneg (norm_nonneg _) _))
      _ = H n * (L x) ^ (C * ((n : ℝ) + 1)) := by
        dsimp [H]
        rw [Finset.sum_mul]
  have hpoint (n : ℕ) (ξ : V) :
      ‖ξ‖ ^ n * ‖𝓕 φ ξ‖ ≤ B n * (L x) ^ (C * ((n : ℝ) + 1)) := by
    have hbase := fourier_weighted_pointwise_of_deriv φ S hφts D hDnonneg hDφ n ξ
    calc
      _ ≤ (2 : ℝ) ^ n * (n + 1 : ℝ) * vol *
          ∑ j ∈ Finset.range (n + 1), D j := hbase
      _ ≤ (2 : ℝ) ^ n * (n + 1 : ℝ) * vol *
          (H n * (L x) ^ (C * ((n : ℝ) + 1))) := by
        exact mul_le_mul_of_nonneg_left (hsumD n)
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hvol)
      _ = B n * (L x) ^ (C * ((n : ℝ) + 1)) := by
        dsimp [B]
        ring
  have hmoment (n : ℕ) :
      (∫ ξ : V, ‖ξ‖ ^ n * ‖𝓕 φ ξ‖) ≤
        M n * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
    have h0 (ξ : V) : ‖𝓕 φ ξ‖ ≤ B 0 * (L x) ^ C := by
      have hh := hpoint 0 ξ
      simpa using hh
    have hmq (ξ : V) :
        ‖ξ‖ ^ (n + q) * ‖𝓕 φ ξ‖ ≤
          B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
      simpa [Nat.cast_add] using hpoint (n + q) ξ
    have hbase := fourier_moment_integral_bound φ q n hqfin
      (B 0 * (L x) ^ C)
      (B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1))) h0 hmq
    have hexp : C ≤ C * ((n + q : ℝ) + 1) := by
      have hnq : 0 ≤ (n + q : ℝ) := by positivity
      have hone : (1 : ℝ) ≤ (n + q : ℝ) + 1 := by linarith
      nlinarith [hC, hone]
    have hpow : (L x) ^ C ≤ (L x) ^ (C * ((n + q : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hL hexp
    have hsum :
        B 0 * (L x) ^ C + B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1)) ≤
          (B 0 + B (n + q)) * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
      calc
        _ ≤ B 0 * (L x) ^ (C * ((n + q : ℝ) + 1)) +
            B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
          exact add_le_add_left (mul_le_mul_of_nonneg_left hpow (hBnonneg 0)) _
        _ = _ := by ring
    calc
      _ ≤ (2 : ℝ) ^ q *
          (B 0 * (L x) ^ C +
            B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1))) * W := by
        simpa [W] using hbase
      _ ≤ (2 : ℝ) ^ q *
          ((B 0 + B (n + q)) * (L x) ^ (C * ((n + q : ℝ) + 1))) * W := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum (by positivity)) hWnonneg
      _ = M n * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
        dsimp [M]
        ring
  let toV : (Fin b → ℝ) → V := fun ξ => WithLp.toLp 2 ξ
  have hmp : MeasurePreserving toV volume (volume : Measure V) := by
    simpa [toV, V] using (PiLp.volume_preserving_toLp (Fin b))
  have hme : MeasurableEmbedding toV := by
    change MeasurableEmbedding
      (WithLp.toLp 2 : (Fin b → ℝ) → WithLp 2 (Fin b → ℝ))
    exact (MeasurableEquiv.toLp 2 (Fin b → ℝ)).measurableEmbedding
  have hmassEuclid :
      (∫ ξ : V, ‖φhat ξ‖) ≤ M 0 * (L x) ^ (C * ((q : ℝ) + 1)) := by
    have hh := hmoment 0
    simpa [φhat] using hh
  let a : (Fin b → ℝ) → ℂ := fun ξ => φhat (toV ξ)
  have ha : Integrable a volume := by
    change Integrable (fun ξ => φhat (toV ξ)) volume
    have hFT : Integrable (φhat : V → ℂ) volume := φhat.integrable
    exact hmp.integrable_comp_of_integrable hFT
  have hmassEq :
      (∫ ξ : Fin b → ℝ, ‖a ξ‖) = ∫ ξ : V, ‖φhat ξ‖ := by
    calc
      _ = ∫ ξ : Fin b → ℝ, (fun v : V => ‖φhat v‖) (toV ξ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        simp [a]
      _ = _ := hmp.integral_comp hme (fun v : V => ‖φhat v‖)
  have hmass : (∫ ξ : Fin b → ℝ, ‖a ξ‖) ≤ (L x) ^ K := by
    rw [hmassEq]
    have hMle : M 0 ≤ L x := by linarith [hMassThreshold]
    calc
      _ ≤ M 0 * (L x) ^ (C * ((q : ℝ) + 1)) := hmassEuclid
      _ ≤ (L x) * (L x) ^ (C * ((q : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hMle
          (Real.rpow_nonneg (le_trans zero_le_one hL) _)
      _ = (L x) ^ K := by
        dsimp [K]
        calc
          _ = (L x) ^ (C * ((q : ℝ) + 1)) * (L x) := by ring
          _ = (L x) ^ (C * ((q : ℝ) + 1) + 1) := by
            calc
              _ = (L x) ^ (C * ((q : ℝ) + 1)) * (L x) ^ (1 : ℝ) := by simp
              _ = _ := (Real.rpow_add hLpos (C * ((q : ℝ) + 1)) 1).symm
  have hmomRawInt (n : ℕ) :
      Integrable (fun ξ : Fin b → ℝ => ‖toV ξ‖ ^ n * ‖a ξ‖) volume := by
    change Integrable
      (fun ξ => ‖toV ξ‖ ^ n * ‖φhat (toV ξ)‖) volume
    exact hmp.integrable_comp_of_integrable (φhat.integrable_pow_mul volume n)
  have hmomEq (n : ℕ) :
      (∫ ξ : Fin b → ℝ, ‖toV ξ‖ ^ n * ‖a ξ‖) =
        ∫ ξ : V, ‖ξ‖ ^ n * ‖φhat ξ‖ := by
    calc
      _ = ∫ ξ : Fin b → ℝ,
          (fun v : V => ‖v‖ ^ n * ‖φhat v‖) (toV ξ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        simp [a]
      _ = _ := hmp.integral_comp hme
        (fun ξ : V => ‖ξ‖ ^ n * ‖φhat ξ‖)
  have htail :
      (∫ ξ in {ξ : Fin b → ℝ | (L x) ^ (C + 1) < ‖ξ‖}, ‖a ξ‖) ≤
        (((L x) ^ (C + 1)) ^ m)⁻¹ * (M m *
          (L x) ^ (C * ((m + q : ℝ) + 1))) := by
    have htail0 := tail_integral_le_moment ha m ((L x) ^ (C + 1))
      (Real.rpow_pos_of_pos hLpos _) (by
        intro ξ
        simpa [toV] using coordinate_norm_le_euclidean b ξ)
      (hmomRawInt m)
    rw [hmomEq m] at htail0
    calc
      _ ≤ (((L x) ^ (C + 1)) ^ m)⁻¹ *
          ∫ ξ : V, ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ := htail0
      _ ≤ (((L x) ^ (C + 1)) ^ m)⁻¹ *
          (M m * (L x) ^ (C * ((m + q : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (by simpa [φhat] using hmoment m)
          (inv_nonneg.mpr (pow_nonneg
            (Real.rpow_nonneg (le_trans zero_le_one hL) _) _))
  have hcutPow : ((L x) ^ (C + 1)) ^ m = (L x) ^ ((C + 1) * (m : ℝ)) := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (le_trans zero_le_one hL) (C + 1) (m : ℝ)]
  have hcutInv : (((L x) ^ (C + 1)) ^ m)⁻¹ =
      (L x) ^ (-((C + 1) * (m : ℝ))) := by
    rw [hcutPow, ← Real.rpow_neg (le_trans zero_le_one hL)]
  have hExp' : C * ((m + q : ℝ) + 1) - (C + 1) * (m : ℝ) ≤ -A := by
    have hcast : (m + q : ℝ) + 1 = ((m + q + 1 : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    exact hExp
  have htailFinal :
      (∫ ξ in {ξ : Fin b → ℝ | (L x) ^ (C + 1) < ‖ξ‖}, ‖a ξ‖) ≤
        KA * (L x) ^ (-A) := by
    calc
      _ ≤ M m * (L x) ^ (C * ((m + q : ℝ) + 1) - (C + 1) * (m : ℝ)) := by
        calc
          _ ≤ (((L x) ^ (C + 1)) ^ m)⁻¹ *
              (M m * (L x) ^ (C * ((m + q : ℝ) + 1))) := htail
          _ = M m * (L x) ^ (C * ((m + q : ℝ) + 1) - (C + 1) * (m : ℝ)) := by
            rw [hcutInv]
            calc
              _ = M m * ((L x) ^ (-((C + 1) * (m : ℝ))) *
                  (L x) ^ (C * ((m + q : ℝ) + 1))) := by ring
              _ = M m * (L x) ^ (-((C + 1) * (m : ℝ)) +
                  C * ((m + q : ℝ) + 1)) := by
                rw [← Real.rpow_add hLpos]
              _ = _ := by
                congr 2
                ring
      _ ≤ KA * (L x) ^ (-A) := by
        calc
          _ ≤ KA * (L x) ^ (C * ((m + q : ℝ) + 1) - (C + 1) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp [KA]; linarith)
              (Real.rpow_nonneg (le_trans zero_le_one hL) _)
          _ ≤ KA * (L x) ^ (-A) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExp') hKA.le
  refine ⟨a, ha, hmass, ?_, htailFinal⟩
  intro y
  have hinv : (𝓕⁻ (𝓕 φ : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) = φ :=
    FourierTransform.fourierInv_fourier_eq φ
  have hEval := congrArg (fun f : 𝓢(V, ℂ) => f (toV y)) hinv
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul] at hEval
  have hIntegral :
      (∫ ξ : Fin b → ℝ, a ξ * e (∑ i, ξ i * y i)) =
        ∫ v : V, (𝓕 φ v) * Complex.exp
          (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I) := by
    calc
      _ = ∫ ξ : Fin b → ℝ,
          (fun v : V => (𝓕 φ v) * Complex.exp
            (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I)) (toV ξ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        have hinner : inner ℝ (toV ξ) (toV y) = ∑ i, ξ i * y i := by
          simpa [toV] using inner_toLp_coord b ξ y
        simp [a, φhat, e, hinner, mul_comm]
      _ = _ := hmp.integral_comp hme
        (fun v : V => φhat v * Complex.exp
          (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I))
  calc
    F y = (φ : V → ℂ) (toV y) := by
      change F y = G (toV y)
      change F y = F (c (toV y))
      have hctoy : c (toV y) = y := by
        change WithLp.ofLp (WithLp.toLp 2 y) = y
        rfl
      rw [hctoy]
    _ = ∫ v : V, (𝓕 φ v) * Complex.exp
          (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I) := by
      calc
        _ = ∫ v : V, Complex.exp
              (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I) * (𝓕 φ v) := hEval.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with v
          ring
    _ = ∫ ξ : Fin b → ℝ, a ξ * e (∑ i, ξ i * y i) := hIntegral.symm
theorem blueprint_lem_fourier_separation: Erdos821.Blueprint.FourierSeparation := by
  exact lem_fourier_separation
end
end Erdos821.Classical
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.Classical.Deriv
def e (t: ℝ): ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
def DerivativeTests: Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ (lo hi lam : ℝ) (j : ℤ) (f : ℝ → ℝ),
    lo ≤ hi → 0 < lam → lam ≤ 1 / 2 → DifferentiableOn ℝ f (Set.Icc lo hi) →
    (MonotoneOn (deriv f) (Set.Icc lo hi) ∨ AntitoneOn (deriv f) (Set.Icc lo hi)) →
    (∀ y ∈ Set.Icc lo hi, j + lam ≤ deriv f y ∧ deriv f y ≤ j + 1 - lam) →
    ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, e (f n)‖ ≤ K / lam) ∧
  (∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ (lo hi lam : ℝ) (f : ℝ → ℝ),
    lo ≤ hi → 0 < lam → ContDiffOn ℝ 2 f (Set.Icc lo hi) →
    (∀ y ∈ Set.Icc lo hi, lam ≤ |iteratedDeriv 2 f y| ∧
      |iteratedDeriv 2 f y| ≤ C * lam) →
    ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, e (f n)‖ ≤
      K * ((hi - lo + 1) * Real.sqrt lam + (Real.sqrt lam)⁻¹))
end Erdos821.Classical.Deriv
namespace Erdos821.Blueprint

end Erdos821.Blueprint
end
end

section
section
open Filter
namespace Erdos408Saving
theorem log_power_eventually (a: ℝ) {b: ℝ} (hb: 0 < b) :
    ∀ᶠ y : ℝ in atTop, (Real.log y)^a ≤ y^b := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hb).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (2:ℝ)] with y hy hy2
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith : 1 ≤ y)) a),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ y) b)] using hy
theorem character_log_saving (A B: ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      0 < q → (q : ℝ) ≤ (Real.log y)^B → χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤
        K * y * (Real.log y)^(-A) := by
  obtain ⟨c, hc, C, hC⟩ := Erdos408.sum_vonMangoldt_mul_char_sub_le
  let K : ℝ := max 1 C
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [log_power_eventually (B*K+A) hc, eventually_ge_atTop (2:ℝ)] with y hsmall hy
  intro q χ hq hqlog hχ
  letI : NeZero q := ⟨hq.ne'⟩
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqpow : (q:ℝ)^C ≤ (Real.log y)^(B*K) := by
    calc
      _ ≤ (q:ℝ)^K := Real.rpow_le_rpow_of_exponent_le hq1 (le_max_right _ _)
      _ ≤ ((Real.log y)^B)^K := Real.rpow_le_rpow (Nat.cast_nonneg _) hqlog hK.le
      _ = _ := (Real.rpow_mul hl.le B K).symm
  have hfactor : (Real.log y)^(B*K)*y^(1-c) ≤ y*(Real.log y)^(-A) := by
    rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl A)]
    calc
      _ = (Real.log y)^(B*K+A)*y^(1-c) := by rw [Real.rpow_add hl]; ring
      _ ≤ y^c*y^(1-c) := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hy0.le _)
      _ = y := by rw [← Real.rpow_add hy0, show c+(1-c)=1 by ring, Real.rpow_one]
  have hproof := hC q χ y hy
  rw [if_neg hχ, sub_zero] at hproof
  refine hproof.trans ?_
  calc
    _ ≤ (K*(Real.log y)^(B*K))*y^(1-c) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) hqpow (Real.rpow_nonneg (Nat.cast_nonneg _) C) hK.le)
        (Real.rpow_nonneg hy0.le _)
    _ = K*((Real.log y)^(B*K)*y^(1-c)) := mul_assoc _ _ _
    _ ≤ K*(y*(Real.log y)^(-A)) := mul_le_mul_of_nonneg_left hfactor hK.le
    _ = _ := (mul_assoc _ _ _).symm
end Erdos408Saving
end
open scoped BigOperators
open Filter MeasureTheory
namespace Erdos821.DivisorHarmonic
open OAI.LargePrimeGaps
theorem primeCharacterError_eventual (A B: ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y : ℝ in atTop,
      ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
        0 < q → (q : ℝ) ≤ (Real.log y)^B → χ ≠ 1 →
        ‖primeCharacterError y χ‖ ≤ M*y*(Real.log y)^(-A) := by
  obtain ⟨M,hM,he⟩ := Erdos408Saving.character_log_saving A B
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with y h
  intro q χ hq hmod hχ
  have hset : Finset.Ioc 0 ⌊y⌋₊ = Finset.Icc 1 ⌊y⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [primeCharacterError, ite_eq_right hχ, sub_zero, primeCharacterPrefix, hset]
  calc
    _ = ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ := by
      apply congrArg (fun z : ℂ => ‖z‖)
      exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
    _ ≤ _ := h q χ hq hmod hχ
noncomputable def thetaCharacterPrefix {q : ℕ}
    (y : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, χ (n : ZMod q) * (theta n : ℂ)
theorem thetaCharacterPrefix_norm_le {q: ℕ} (y: ℝ)
    (χ : DirichletCharacter ℂ q) (hy : 1 ≤ y) (hχ : χ ≠ 1) :
    ‖thetaCharacterPrefix y χ‖ ≤
      ‖primeCharacterError y χ‖ + 2 * Real.sqrt y * Real.log y := by
  let X : ℕ := ⌊y⌋₊
  have hX : 1 ≤ X := by
    apply (Nat.le_floor_iff (show 0 ≤ y by linarith)).2
    exact_mod_cast hy
  have hXreal : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXle : (X : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hsum :
      primeCharacterPrefix y χ - thetaCharacterPrefix y χ =
        ∑ n ∈ Finset.Ioc 0 X,
          χ (n : ZMod q) *
            ((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ) := by
    simp only [primeCharacterPrefix, thetaCharacterPrefix, X]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    push_cast
    rw [← mul_sub]
  have hdiff :
      ‖primeCharacterPrefix y χ - thetaCharacterPrefix y χ‖ ≤
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    rw [hsum]
    calc
      ‖∑ n ∈ Finset.Ioc 0 X,
          χ (n : ZMod q) *
            ((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ)‖ ≤
          ∑ n ∈ Finset.Ioc 0 X,
            ‖χ (n : ZMod q) *
              ((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc 0 X,
            (ArithmeticFunction.vonMangoldt n - theta n : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnonneg :
              0 ≤ ArithmeticFunction.vonMangoldt n - theta n :=
            sub_nonneg.mpr (theta_le_vonMangoldt n)
          calc
            ‖χ (n : ZMod q) *
                ((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ)‖ =
                ‖χ (n : ZMod q)‖ *
                  ‖((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ)‖ :=
                    norm_mul _ _
            _ = ‖χ (n : ZMod q)‖ *
                  (ArithmeticFunction.vonMangoldt n - theta n : ℝ) := by
                    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
            _ ≤ 1 * (ArithmeticFunction.vonMangoldt n - theta n : ℝ) :=
              mul_le_mul_of_nonneg_right (χ.norm_le_one _) hnonneg
            _ = ArithmeticFunction.vonMangoldt n - theta n := by ring
      _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) :=
        sum_vonMangoldt_sub_theta X
      _ ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
        Chebyshev.psi_sub_theta_le hXreal
  have hlogXnonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXreal
  have hlogXle : Real.log (X : ℝ) ≤ Real.log y :=
    Real.log_le_log (by linarith) hXle
  have hsqrtXle : Real.sqrt (X : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt hXle
  have hmain :
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤
        2 * Real.sqrt y * Real.log y := by
    have hprod := mul_le_mul hsqrtXle hlogXle hlogXnonneg (Real.sqrt_nonneg y)
    calc
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) =
          2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ 2 * (Real.sqrt y * Real.log y) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 2 * Real.sqrt y * Real.log y := by ring
  have herr : ‖primeCharacterError y χ‖ = ‖primeCharacterPrefix y χ‖ := by
    simp [primeCharacterError, hχ]
  calc
    ‖thetaCharacterPrefix y χ‖ =
        ‖primeCharacterPrefix y χ -
          (primeCharacterPrefix y χ - thetaCharacterPrefix y χ)‖ := by
            congr 1
            ring
    _ ≤ ‖primeCharacterPrefix y χ‖ +
          ‖primeCharacterPrefix y χ - thetaCharacterPrefix y χ‖ := norm_sub_le _ _
    _ ≤ ‖primeCharacterError y χ‖ + 2 * Real.sqrt y * Real.log y := by
      rw [herr]
      exact add_le_add (le_rfl) (hdiff.trans hmain)
theorem thetaCharacterPrefix_log_bound (A B: ℝ)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop,
      ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
        0 < q → (q : ℝ) ≤ (Real.log y) ^ B → χ ≠ 1 →
        ‖thetaCharacterPrefix y χ‖ ≤ K * y * (Real.log y) ^ (-A) := by
  let c₀ : ℝ := (Real.log 2)⁻¹
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    positivity
  obtain ⟨M, hM, hSW⟩ :=
    primeCharacterError_eventual (A + 1) B
  have hlogEvent : ∀ᶠ y : ℝ in atTop, 2 ≤ Real.log y := by
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with y hy
    calc
      2 = Real.log (Real.exp 2) := by simp
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos _) hy
  have hSWPowerEvent : ∀ᶠ y : ℝ in atTop,
      (Real.log y) ^ (2 * (A + 1) + 2) ≤ y := by
    simpa only [Real.rpow_one] using
      (Erdos408Saving.log_power_eventually (2 * (A + 1) + 2) (by norm_num : (0 : ℝ) < 1))
  have hConductorPowerEvent : ∀ᶠ y : ℝ in atTop,
      (Real.log y) ^ (A + B + 3) ≤ Real.sqrt y := by
    filter_upwards [Erdos408Saving.log_power_eventually (A + B + 3)
      (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))] with y hy
    simpa only [Real.sqrt_eq_rpow] using hy
  have hPrimePowerEvent : ∀ᶠ y : ℝ in atTop,
      (Real.log y) ^ (A + 2) ≤ Real.sqrt y := by
    filter_upwards [Erdos408Saving.log_power_eventually (A + 2)
      (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))] with y hy
    simpa only [Real.sqrt_eq_rpow] using hy
  have hLargeEvent : ∀ᶠ y : ℝ in atTop, c₀ ^ 2 ≤ y :=
    eventually_ge_atTop (c₀ ^ 2)
  have hEvents : ∀ᶠ y : ℝ in atTop,
      2 ≤ Real.log y ∧
      (Real.log y) ^ (2 * (A + 1) + 2) ≤ y ∧
      (Real.log y) ^ (A + B + 3) ≤ Real.sqrt y ∧
      (Real.log y) ^ (A + 2) ≤ Real.sqrt y ∧ c₀ ^ 2 ≤ y := by
    filter_upwards [hlogEvent, hSWPowerEvent, hConductorPowerEvent,
      hPrimePowerEvent, hLargeEvent] with y hlog hSWp hCp hPp hlarge
    exact ⟨hlog, hSWp, hCp, hPp, hlarge⟩
  refine ⟨M + 2, by linarith, ?_⟩
  filter_upwards [hEvents, hSW] with y hY hSWy
  rcases hY with ⟨hLtwo, hSWpower, hCpower, hPpower, hlarge⟩
  intro q χ hq hqlog hχ
  let L : ℝ := Real.log y
  have hLtwo' : 2 ≤ L := by simpa [L] using hLtwo
  have hLpos : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hypos : 0 < y := by
    have hc₀sq : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
    exact lt_of_lt_of_le hc₀sq hlarge
  have hSWpower' : L ^ (2 * (A + 1) + 2) ≤ y := by
    simpa [L] using hSWpower
  have hYexp : Real.exp L = y := by
    dsimp [L]
    exact Real.exp_log hypos
  have hYtwo : 2 ≤ y := by
    calc
      2 ≤ Real.exp 2 := by
        have h := Real.add_one_le_exp 2
        linarith
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = y := hYexp
  have hlog1 : 1 ≤ Real.log y := by simpa [L] using hLone
  have herror := (hSWy q χ hq hqlog hχ).trans (le_add_of_nonneg_right
      (show 0 ≤ (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log (q : ℝ) from
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q from hq)))))
  have htheta := thetaCharacterPrefix_norm_le y χ (by linarith) hχ
  have hXone : 1 ≤ ⌊y⌋₊ := by
    apply (Nat.le_floor_iff (show 0 ≤ y by linarith)).2
    exact_mod_cast (show (1 : ℝ) ≤ y by linarith)
  have hXne : ⌊y⌋₊ ≠ 0 := by omega
  have hXle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hNatPow : 2 ^ Nat.log 2 ⌊y⌋₊ ≤ ⌊y⌋₊ :=
    Nat.pow_log_le_self 2 hXne
  have hNatPowReal : (2 : ℝ) ^ Nat.log 2 ⌊y⌋₊ ≤ (⌊y⌋₊ : ℝ) := by
    exact_mod_cast hNatPow
  have hNatLogMul :
      (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log 2 ≤ L := by
    calc
      _ = Real.log ((2 : ℝ) ^ Nat.log 2 ⌊y⌋₊) := by
        rw [Real.log_pow]
      _ ≤ Real.log y :=
        Real.log_le_log (by positivity) (hNatPowReal.trans hXle)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNatLog :
      (Nat.log 2 ⌊y⌋₊ : ℝ) ≤ L / Real.log 2 := by
    apply (le_div_iff₀ hlog2pos).2
    simpa [mul_comm] using hNatLogMul
  have hqone : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hq)
  have hqreal : 1 ≤ (q : ℝ) := by exact_mod_cast hqone
  have hlogqnonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqreal
  have hlogqle : Real.log (q : ℝ) ≤ (q : ℝ) := Real.log_le_self (by positivity)
  have hmulRpow (u v : ℝ) : L ^ u * L ^ v = L ^ (u + v) := by
    rw [← Real.rpow_add hLpos]
  have hLmul (u : ℝ) : L ^ u * L = L ^ (u + 1) := by
    calc
      L ^ u * L = L ^ u * L ^ 1 := by rw [Real.rpow_one]
      _ = L ^ (u + 1) := hmulRpow u 1
  have hconductor :
      (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log (q : ℝ) ≤ c₀ * L ^ (B + 1) := by
    calc
      _ ≤ (L / Real.log 2) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right hNatLog hlogqnonneg
      _ ≤ (L / Real.log 2) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogqle (by positivity)
      _ ≤ (L / Real.log 2) * L ^ B :=
        mul_le_mul_of_nonneg_left hqlog (by positivity)
      _ = c₀ * L ^ (B + 1) := by
        dsimp [c₀]
        calc
          _ = (Real.log 2)⁻¹ * (L ^ B * L) := by ring
          _ = (Real.log 2)⁻¹ * L ^ (B + 1) := by rw [hLmul B]
  have hconductorAbs :
      (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log (q : ℝ) ≤ y / L ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)).2
    calc
      _ * L ^ A ≤ c₀ * L ^ (B + 1) * L ^ A :=
        mul_le_mul_of_nonneg_right hconductor (by positivity)
      _ = c₀ * L ^ (A + B + 1) := by
        calc
          _ = c₀ * (L ^ (B + 1) * L ^ A) := by ring
          _ = c₀ * L ^ (A + B + 1) := by
            rw [hmulRpow (B + 1) A]
            congr 1
            simp [add_comm, add_assoc]
      _ ≤ c₀ * L ^ (A + B + 3) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hLone (by linarith)) hc₀.le
      _ ≤ c₀ * Real.sqrt y := mul_le_mul_of_nonneg_left hCpower hc₀.le
      _ ≤ y := by
        have hsqrtSq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by linarith)
        have hsqrtSq' : Real.sqrt y * Real.sqrt y = y := by
          simpa only [pow_two] using hsqrtSq
        have hc₀sqrt : c₀ ≤ Real.sqrt y := by
          nlinarith [hsqrtSq', hlarge, sq_nonneg (c₀ - Real.sqrt y),
            Real.sqrt_nonneg y, hc₀.le]
        calc
          c₀ * Real.sqrt y ≤ Real.sqrt y * Real.sqrt y :=
            mul_le_mul_of_nonneg_right hc₀sqrt (Real.sqrt_nonneg y)
          _ = y := hsqrtSq'
  have hprimePower :
      2 * Real.sqrt y * L ≤ y / L ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)).2
    have hLprod : L * L ^ A = L ^ (A + 1) := by
      calc
        _ = L ^ 1 * L ^ A := by rw [Real.rpow_one]
        _ = L ^ (1 + A) := hmulRpow 1 A
        _ = L ^ (A + 1) := by congr 1; ring
    have hstep : 2 * L ^ (A + 1) ≤ L ^ (A + 2) := by
      calc
        _ = L ^ (A + 1) * 2 := by ring
        _ ≤ L ^ (A + 1) * L :=
          mul_le_mul_of_nonneg_left hLtwo' (Real.rpow_nonneg (le_of_lt hLpos) _)
        _ = L ^ (A + 2) := by
          calc
            _ = L ^ (A + 1 + 1) := hLmul (A + 1)
            _ = L ^ (A + 2) := by congr 1; ring
    calc
      _ = Real.sqrt y * (2 * (L * L ^ A)) := by ring
      _ = Real.sqrt y * (2 * L ^ (A + 1)) := by rw [hLprod]
      _ ≤ Real.sqrt y * L ^ (A + 2) :=
        mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg y)
      _ ≤ Real.sqrt y * Real.sqrt y :=
        mul_le_mul_of_nonneg_left hPpower (Real.sqrt_nonneg y)
      _ = y := by
        simpa only [pow_two] using (Real.sq_sqrt (by linarith : 0 ≤ y))
  have hmainSW :
      M * y * L ^ (-(A + 1)) ≤ M * (y / L ^ A) := by
    calc
      _ ≤ M * y * L ^ (-A) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hLone (by linarith))
          (mul_nonneg hM.le hypos.le)
      _ = M * (y / L ^ A) := by
        rw [Real.rpow_neg hLpos.le]
        ring
  calc
    ‖thetaCharacterPrefix y χ‖ ≤
        ‖primeCharacterError y χ‖ + 2 * Real.sqrt y * L := by
      simpa [L] using htheta
    _ ≤ (M * y * L ^ (-(A + 1)) +
          (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log (q : ℝ)) +
          2 * Real.sqrt y * L := add_le_add herror le_rfl
    _ ≤ M * (y / L ^ A) + (y / L ^ A) + (y / L ^ A) := by
      exact add_le_add (add_le_add hmainSW hconductorAbs) hprimePower
    _ = (M + 2) * y * L ^ (-A) := by
      rw [Real.rpow_neg hLpos.le]
      ring
noncomputable def thetaMellinWeight (t y : ℝ) : ℂ :=
  Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ * (Real.log y : ℂ)⁻¹
theorem thetaMellinWeight_deriv_norm_le (t y: ℝ) (hy: 0 < y)
    (hlog : 1 ≤ Real.log y) :
    ‖deriv (thetaMellinWeight t) y‖ ≤ (|t| + 2) / (y ^ 2 * Real.log y) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hlogpos : 0 < Real.log y := lt_of_lt_of_le (by norm_num) hlog
  have hlogC : (Real.log y : ℂ) ≠ 0 := by exact_mod_cast hlogpos.ne'
  have hm : HasDerivAt (fun z : ℝ => Erdos821.Blueprint.Analytic.mellin z t)
      ((Complex.I * (t : ℂ) * (y : ℂ)⁻¹) *
        Erdos821.Blueprint.Analytic.mellin y t) y := by
    have hlog' := HasDerivAt.ofReal_comp (Real.hasDerivAt_log hy.ne')
    convert (hlog'.const_mul (Complex.I * (t : ℂ))).cexp using 1 <;>
      simp [Erdos821.Blueprint.Analytic.mellin]; ring
  have hid : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y :=
    HasDerivAt.ofReal_comp (hasDerivAt_id y)
  have hyInv := hid.inv hyC
  have hlogInv :=
    (HasDerivAt.ofReal_comp (Real.hasDerivAt_log hy.ne')).inv hlogC
  have hweight := (hm.mul hyInv).mul hlogInv
  change ‖deriv ((fun z : ℝ => Erdos821.Blueprint.Analytic.mellin z t) *
    (fun z : ℝ => (z : ℂ))⁻¹ *
    (fun z : ℝ => (Real.log z : ℂ))⁻¹) y‖ ≤ _
  rw [hweight.deriv]
  change ‖((Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
      Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ +
      Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)) *
      (Real.log y : ℂ)⁻¹ +
      Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
        (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2))‖ ≤ _
  have hmnorm : ‖Erdos821.Blueprint.Analytic.mellin y t‖ = 1 := by
    simp [Erdos821.Blueprint.Analytic.mellin, Complex.norm_exp, Complex.mul_re]
  have hInorm : ‖Complex.I‖ = 1 := by simp
  have hynorm : ‖(y : ℂ)‖ = y := by simp [abs_of_pos hy]
  have hlognorm : ‖(Real.log y : ℂ)‖ = Real.log y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogpos]
  have hterm₁ :
      ‖Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
        Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹‖ = |t| / y ^ 2 := by
    simp [norm_inv, hmnorm, hInorm, hynorm, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hterm₂ :
      ‖Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)‖ = 1 / y ^ 2 := by
    simp [hmnorm]
  have hterm₃ :
      ‖Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
        (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2)‖ =
        1 / (y ^ 2 * (Real.log y) ^ 2) := by
    simp [norm_inv, hmnorm, abs_of_pos hy, abs_of_pos hlogpos]
    ring
  calc
    _ ≤ ‖Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
          Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ +
          Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)‖ *
        ‖((Real.log y : ℂ)⁻¹)‖ +
        ‖Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
          (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2)‖ := by
      calc
        _ ≤ ‖(Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
              Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ +
              Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)) *
              (Real.log y : ℂ)⁻¹‖ +
            ‖Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
              (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2)‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul]
    _ ≤ (|t| / y ^ 2 + 1 / y ^ 2) * (1 / Real.log y) +
          1 / (y ^ 2 * (Real.log y) ^ 2) := by
      have hab := norm_add_le
        (Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
          Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹)
        (Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2))
      calc
        _ ≤ (‖Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
              Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹‖ +
              ‖Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)‖) *
              ‖(Real.log y : ℂ)⁻¹‖ +
            ‖Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
              (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2)‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) le_rfl
        _ = _ := by
          rw [hterm₁, hterm₂, hterm₃, norm_inv, hlognorm]
          simp [one_div]
    _ ≤ (|t| + 2) / (y ^ 2 * Real.log y) := by
      have hinv : 1 / Real.log y ≤ 1 := by
        apply (div_le_iff₀ hlogpos).2
        linarith
      have hden : 0 < y ^ 2 * Real.log y := by positivity
      have hEq : (|t| / y ^ 2 + 1 / y ^ 2) * (1 / Real.log y) +
          1 / (y ^ 2 * (Real.log y) ^ 2) =
          (|t| + 1 + 1 / Real.log y) / (y ^ 2 * Real.log y) := by
        field_simp
      rw [hEq]
      apply (div_le_div_iff₀ hden hden).2
      nlinarith [abs_nonneg t]
end Erdos821.DivisorHarmonic
namespace Erdos821.Blueprint
open Analytic
open OAI.LargePrimeGaps
set_option maxHeartbeats 1000000 in
theorem HarmonicCharacters_proof: HarmonicCharacters := by
  intro c C B A hc hC hB hA
  let E : ℝ := A + B + 2
  let D : ℝ := 2 * E / c
  let β : ℝ := 2 * B / c
  have hE : 0 < E := by dsimp [E]; linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨M, hM, hThetaEventually⟩ :=
    Erdos821.DivisorHarmonic.thetaCharacterPrefix_log_bound D β hD hβ
  obtain ⟨Yθ, hThetaFrom⟩ := Filter.eventually_atTop.1 hThetaEventually
  let Ybig : ℝ := max 1 Yθ
  have hLogLim : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hULim : Tendsto (fun x : ℝ => (Real.log x) ^ (c / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < c / 2)).comp hLogLim
  have hXEvents : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ 1 ≤ Real.log x ∧ 3 ≤ (Real.log x) ^ (c / 2) ∧
        Real.log Ybig ≤ (Real.log x) ^ (c / 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hLogLim.eventually_ge_atTop 1, hULim.eventually_ge_atTop 3,
      hULim.eventually_ge_atTop (Real.log Ybig)] with x hx hL hU hY
    exact ⟨hx, hL, hU, hY⟩
  refine ⟨(2 + 6 * C) * M, by positivity, ?_⟩
  filter_upwards [hXEvents] with x hx
  rcases hx with ⟨hx2, hLone, hu3, hYbigLog⟩
  let L : ℝ := Real.log x
  let u : ℝ := L ^ (c / 2)
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hLone' : 1 ≤ L := by simpa [L] using hLone
  have hu3' : 3 ≤ u := by simpa [L, u] using hu3
  have hYbigLog' : Real.log Ybig ≤ u := by simpa [L, u] using hYbigLog
  have hU_sq : u ^ 2 = L ^ c := by
    dsimp [u]
    rw [pow_two, ← Real.rpow_add hLpos]
    congr 1
    ring
  have hExp2u : 2 ≤ Real.exp (2 * u) := by
    have h := Real.add_one_le_exp (2 * u)
    linarith [hu3']
  have hExpU : 2 * Real.exp u ≤ Real.exp (L ^ c) := by
    calc
      2 * Real.exp u ≤ Real.exp u * Real.exp (2 * u) := by
        nlinarith [Real.exp_pos u, hExp2u]
      _ = Real.exp (u + 2 * u) := by rw [← Real.exp_add]
      _ ≤ Real.exp (u ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hu3']
      _ = Real.exp (L ^ c) := by rw [hU_sq]
  have hLpow : 1 ≤ L ^ c := by
    calc
      1 = (1 : ℝ) ^ c := by simp
      _ ≤ L ^ c := Real.rpow_le_rpow (by norm_num) hLone' (by linarith)
  have hExpLtwo : 2 ≤ Real.exp (L ^ c) := by
    have h := Real.add_one_le_exp (L ^ c)
    linarith [hLpow]
  intro lo hi t r χ hlo hlohi hhi hr hrLog hχ ht
  let a : ℕ := ⌈lo⌉₊
  let n : ℕ := a - 1
  let m : ℕ := ⌊hi⌋₊
  have hloPos : 0 < lo := by
    have hlo' : Real.exp (L ^ c) ≤ lo := by simpa [L, Analytic.L] using hlo
    exact (Real.exp_pos _).trans_le hlo'
  have haPos : 1 ≤ a := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro ha0
    have hloNonpos : lo ≤ 0 := (Nat.ceil_eq_zero.mp (by simpa [a] using ha0))
    linarith
  have hna : n + 1 = a := by
    dsimp [n]
    exact Nat.sub_add_cancel haPos
  have haLeLo : lo ≤ (a : ℝ) := by
    dsimp [a]
    exact_mod_cast Nat.le_ceil lo
  have hnCast : (n : ℝ) = (a : ℝ) - 1 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega : 1 ≤ a)]
    simp
  have hloLarge : 2 ≤ lo := by
    calc
      2 ≤ Real.exp (L ^ c) := hExpLtwo
      _ ≤ lo := hlo
  have hloExp : Real.exp (L ^ c) ≤ lo := by simpa [L, Analytic.L] using hlo
  have hnLeLo : lo - 1 ≤ (n : ℝ) := by
    rw [hnCast]
    linarith
  have hnHalf : lo / 2 ≤ (n : ℝ) := by
    have : lo / 2 ≤ lo - 1 := by linarith
    exact this.trans hnLeLo
  have hnExp : Real.exp u ≤ (n : ℝ) := by
    have huExp : Real.exp u ≤ Real.exp (L ^ c) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      nlinarith [hExpU]
    calc
      Real.exp u ≤ Real.exp (L ^ c) / 2 := huExp
      _ ≤ lo / 2 := by exact div_le_div_of_nonneg_right hloExp (by norm_num)
      _ ≤ (n : ℝ) := hnHalf
  have hYθLe : Yθ ≤ Real.exp u := by
    have hYexp : Ybig ≤ Real.exp u := by
      calc
        Ybig = Real.exp (Real.log Ybig) := by
          rw [Real.exp_log]
          dsimp [Ybig]
          positivity
        _ ≤ Real.exp u := Real.exp_le_exp.mpr hYbigLog'
    exact le_trans (le_max_right 1 Yθ) hYexp
  have hnYθ : Yθ ≤ (n : ℝ) := hYθLe.trans hnExp
  have hnOne : 1 ≤ (n : ℝ) := by
    have h : 1 < Real.exp u := by
      have := Real.add_one_le_exp u
      have huPos : 0 < u := by linarith
      linarith
    linarith
  have hnNatOne : 1 ≤ n := by exact_mod_cast hnOne
  have hnm : n ≤ m := by
    have hhiFloor : hi ≤ ((m + 1 : ℕ) : ℝ) := by
      dsimp [m]
      exact_mod_cast (Nat.lt_floor_add_one hi).le
    have haUpper : a ≤ m + 1 := by
      dsimp [a]
      apply Nat.ceil_le.mpr
      exact hlohi.trans hhiFloor
    dsimp [n]
    omega
  have hnmReal : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hmOne : 1 ≤ (m : ℝ) := by exact hnOne.trans hnmReal
  have hmPos : 0 < (m : ℝ) := by linarith
  have hmLeHi : (m : ℝ) ≤ hi := by
    dsimp [m]
    exact Nat.floor_le (by linarith [hloPos, hlohi])
  have hLogN : u ≤ Real.log (n : ℝ) := by
    calc
      u = Real.log (Real.exp u) := by rw [Real.log_exp]
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hnExp
  have hBetaPow : u ^ β = L ^ B := by
    dsimp [β]
    rw [← Real.rpow_mul hLpos.le (c / 2) (2 * B / c)]
    congr 1
    field_simp
  have hDPow : u ^ (-D) = L ^ (-E) := by
    dsimp [D]
    rw [← Real.rpow_mul hLpos.le (c / 2) (- (2 * E / c))]
    congr 1
    field_simp
  have hLocalTheta (y : ℝ) (hny : (n : ℝ) ≤ y) :
      ‖Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ‖ ≤
        M * y * L ^ (-E) := by
    have hyPos : 0 < y := by linarith [hnOne]
    have hLogLower : u ≤ Real.log y := by
      calc
        u ≤ Real.log (n : ℝ) := hLogN
        _ ≤ Real.log y := Real.log_le_log (by linarith [hnOne]) hny
    have hqβ : (r : ℝ) ≤ (Real.log y) ^ β := by
      calc
        (r : ℝ) ≤ L ^ B := hrLog
        _ = u ^ β := hBetaPow.symm
        _ ≤ (Real.log y) ^ β :=
          Real.rpow_le_rpow (by positivity) hLogLower hβ.le
    have hTheta := hThetaFrom y (hnYθ.trans hny) r χ (by omega) hqβ hχ
    have hPower : (Real.log y) ^ (-D) ≤ L ^ (-E) := by
      calc
        (Real.log y) ^ (-D) ≤ u ^ (-D) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hLogN]) hLogLower (by linarith [hD])
        _ = L ^ (-E) := hDPow
    exact hTheta.trans <| mul_le_mul_of_nonneg_left hPower
      (mul_nonneg hM.le hyPos.le)
  let coeff : ℕ → ℂ := fun k =>
    if n < k then χ (k : ZMod r) * (theta k : ℂ) else 0
  let partialTheta : ℝ → ℂ := fun y =>
    ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, coeff k
  have hPrefix (y : ℝ) (hny : (n : ℝ) ≤ y) :
      partialTheta y = Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ -
        Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ := by
    have hfloor : n ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith [hny])).2 hny
    have hfiltered :
        (Finset.Icc 0 ⌊y⌋₊).filter (fun k => n < k) = Finset.Ioc n ⌊y⌋₊ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hlocal :
        (∑ k ∈ Finset.Icc 0 ⌊y⌋₊, coeff k) =
          ∑ k ∈ Finset.Ioc n ⌊y⌋₊, χ (k : ZMod r) * (theta k : ℂ) := by
      change (∑ k ∈ Finset.Icc 0 ⌊y⌋₊,
        if n < k then χ (k : ZMod r) * (theta k : ℂ) else 0) = _
      rw [← hfiltered]
      simp only [Finset.sum_filter]
    have hsplit :
        (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, χ (k : ZMod r) * (theta k : ℂ)) =
          (∑ k ∈ Finset.Ioc 0 n, χ (k : ZMod r) * (theta k : ℂ)) +
            ∑ k ∈ Finset.Ioc n ⌊y⌋₊, χ (k : ZMod r) * (theta k : ℂ) := by
      rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) hfloor]
      exact Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_rfl : n ≤ n))
    have hTn : Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ =
        ∑ k ∈ Finset.Ioc 0 n, χ (k : ZMod r) * (theta k : ℂ) := by
      simp [Erdos821.DivisorHarmonic.thetaCharacterPrefix]
    calc
      partialTheta y = ∑ k ∈ Finset.Ioc n ⌊y⌋₊,
          χ (k : ZMod r) * (theta k : ℂ) := hlocal
      _ = (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊,
            χ (k : ZMod r) * (theta k : ℂ)) -
          ∑ k ∈ Finset.Ioc 0 n, χ (k : ZMod r) * (theta k : ℂ) := by
            rw [hsplit]
            abel
      _ = Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ -
            Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ := by
              rw [Erdos821.DivisorHarmonic.thetaCharacterPrefix, hTn]
  have hPrefixNorm (y : ℝ) (hny : (n : ℝ) ≤ y) :
      ‖partialTheta y‖ ≤ 2 * M * y * L ^ (-E) := by
    rw [hPrefix y hny]
    have hyBound := hLocalTheta y hny
    have hnBound := hLocalTheta (n : ℝ) le_rfl
    calc
      ‖Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ -
          Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ‖ ≤
          ‖Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ‖ +
            ‖Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ‖ := norm_sub_le _ _
      _ ≤ M * y * L ^ (-E) + M * (n : ℝ) * L ^ (-E) := add_le_add hyBound hnBound
      _ ≤ 2 * M * y * L ^ (-E) := by
        have hMR : 0 ≤ M * L ^ (-E) :=
          mul_nonneg hM.le (Real.rpow_nonneg hLpos.le _)
        calc
          _ = M * L ^ (-E) * (y + (n : ℝ)) := by ring
          _ ≤ M * L ^ (-E) * (y + y) :=
            mul_le_mul_of_nonneg_left (by linarith [hny]) hMR
          _ = 2 * M * y * L ^ (-E) := by ring
  have haEq : a = n + 1 := hna.symm
  have hPrimeInterval :
      (Finset.Icc a m).filter Nat.Prime = (Finset.Ioc n m).filter Nat.Prime := by
    have haSucc : a = Nat.succ n := by omega
    rw [haSucc]
    have hIcc : Finset.Icc (Nat.succ n) m = Finset.Ioc n m := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hIcc]
  let weight : ℝ → ℂ := Erdos821.DivisorHarmonic.thetaMellinWeight t
  have hWeightedEq :
      (∑ p ∈ (Finset.Icc a m).filter Nat.Prime,
          χ (p : ZMod r) * mellin (p : ℝ) t / (p : ℂ)) =
        ∑ k ∈ Finset.Ioc n m, weight (k : ℝ) * coeff k := by
    rw [hPrimeInterval, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    have hnk : n < k := (Finset.mem_Ioc.mp hk).1
    by_cases hprime : Nat.Prime k
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hprime.pos
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hprime.ne_zero
      have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
      have hlogne : (Real.log (k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogpos.ne'
      simp only [weight, coeff, ite_eq_left hnk,
        Erdos821.DivisorHarmonic.thetaMellinWeight,
        OAI.LargePrimeGaps.theta, ite_eq_left hprime]
      field_simp [hkC, hlogne]
      have hkCast : ((k : ℝ) : ℂ) = (k : ℂ) := by norm_cast
      rw [hkCast]
    · simp only [coeff, ite_eq_left hnk, OAI.LargePrimeGaps.theta, ite_eq_right hprime]
      simp
  let s : Set ℝ := Set.Ioi 1
  have hlogRealCD : ContDiffOn ℝ 2 Real.log s := by
    apply (Real.contDiffOn_log (n := 2)).mono
    intro y hy
    change y ≠ 0
    have hy1 : 1 < y := Set.mem_Ioi.mp hy
    linarith
  have hlogComplexCD : ContDiffOn ℝ 2 (fun y : ℝ => (Real.log y : ℂ)) s := by
    change ContDiffOn ℝ 2 (Complex.ofRealCLM ∘ Real.log) s
    exact hlogRealCD.continuousLinearMap_comp Complex.ofRealCLM
  have hinnerCD : ContDiffOn ℝ 2
      (fun y : ℝ => Complex.I * (t : ℂ) * (Real.log y : ℂ)) s := by
    have h := ContDiffOn.const_smul (Complex.I * (t : ℂ)) hlogComplexCD
    simpa only [smul_eq_mul] using h
  have hmellinCD : ContDiffOn ℝ 2 (fun y : ℝ => mellin y t) s := by
    change ContDiffOn ℝ 2
      (fun y : ℝ => Complex.exp (Complex.I * (t : ℂ) * (Real.log y : ℂ))) s
    exact Complex.contDiff_exp.comp_contDiffOn hinnerCD
  have hyComplexCD : ContDiffOn ℝ 2 (fun y : ℝ => (y : ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffOn
  have hyInvCD : ContDiffOn ℝ 2 (fun y : ℝ => (y : ℂ)⁻¹) s :=
    hyComplexCD.inv (by
      intro y hy
      exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hy))))
  have hlogInvCD : ContDiffOn ℝ 2 (fun y : ℝ => (Real.log y : ℂ)⁻¹) s :=
    hlogComplexCD.inv (by
      intro y hy
      exact_mod_cast (Real.log_pos (Set.mem_Ioi.mp hy)).ne')
  have hweightCD : ContDiffOn ℝ 2 weight s := by
    change ContDiffOn ℝ 2
      (fun y : ℝ => mellin y t * (y : ℂ)⁻¹ * (Real.log y : ℂ)⁻¹) s
    exact (hmellinCD.mul hyInvCD).mul hlogInvCD
  have hwDiff : ∀ y ∈ Set.Icc (n : ℝ) (m : ℝ),
      DifferentiableAt ℝ weight y := by
    intro y hy
    have hygt1 : y ∈ s := by
      have hnexp1 : 1 < (n : ℝ) := by linarith [hnExp, Real.add_one_le_exp u]
      exact Set.mem_Ioi.mpr (lt_of_lt_of_le hnexp1 hy.1)
    exact (hweightCD.differentiableOn (by norm_num) y hygt1).differentiableAt
      (isOpen_Ioi.mem_nhds hygt1)
  have hderivCont : ContinuousOn (deriv weight) s :=
    (hweightCD.deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn
  have hIccSub : Set.Icc (n : ℝ) (m : ℝ) ⊆ Set.Ioi 1 := by
    intro y hy
    have hnexp1 : 1 < (n : ℝ) := by linarith [hnExp, Real.add_one_le_exp u]
    exact lt_of_lt_of_le hnexp1 hy.1
  have hderivIntegrable : IntegrableOn (deriv weight) (Set.Icc (n : ℝ) (m : ℝ)) :=
    (hderivCont.mono hIccSub).integrableOn_Icc
  have hProdIntegrable : IntegrableOn
      (fun y : ℝ => deriv weight y * partialTheta y) (Set.Icc (n : ℝ) (m : ℝ)) := by
    simpa only [partialTheta] using
      (integrableOn_mul_sum_Icc coeff (by positivity : (0 : ℝ) ≤ (n : ℝ)) hderivIntegrable)
  have hNormIntegrable : IntegrableOn
      (fun y : ℝ => ‖deriv weight y * partialTheta y‖) (Set.Icc (n : ℝ) (m : ℝ)) :=
    hProdIntegrable.norm
  let R : ℝ := 2 * M * (|t| + 2) * L ^ (-E)
  have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
  have hInvLog (y : ℝ) (hy : (n : ℝ) ≤ y) :
      1 ≤ Real.log y := by
    have hly : u ≤ Real.log y := by
      calc
        u ≤ Real.log (n : ℝ) := hLogN
        _ ≤ Real.log y := Real.log_le_log (by linarith [hnOne]) hy
    linarith [hu3']
  have hIntPointwise (y : ℝ) (hy : y ∈ Set.Icc (n : ℝ) (m : ℝ)) :
      ‖deriv weight y * partialTheta y‖ ≤ R * y⁻¹ := by
    have hypos : 0 < y := by linarith [hnOne, hy.1]
    have hlogy := hInvLog y hy.1
    have hderiv := Erdos821.DivisorHarmonic.thetaMellinWeight_deriv_norm_le t y hypos hlogy
    have hpartialTheta := hPrefixNorm y hy.1
    have hdenCompare : (|t| + 2) / (y ^ 2 * Real.log y) ≤ (|t| + 2) / y ^ 2 := by
      have hden₁ : 0 < y ^ 2 * Real.log y := by positivity
      have hden₂ : 0 < y ^ 2 := by positivity
      have hdenOrder : y ^ 2 ≤ y ^ 2 * Real.log y := by
        calc
          y ^ 2 = y ^ 2 * 1 := by ring
          _ ≤ y ^ 2 * Real.log y :=
            mul_le_mul_of_nonneg_left hlogy (sq_nonneg y)
      apply (div_le_div_iff₀ hden₁ hden₂).2
      exact mul_le_mul_of_nonneg_left hdenOrder (by positivity)
    calc
      ‖deriv weight y * partialTheta y‖ = ‖deriv weight y‖ * ‖partialTheta y‖ := norm_mul _ _
      _ ≤ ((|t| + 2) / (y ^ 2 * Real.log y)) *
            (2 * M * y * L ^ (-E)) :=
          mul_le_mul hderiv hpartialTheta (norm_nonneg _) (by positivity)
      _ ≤ ((|t| + 2) / y ^ 2) * (2 * M * y * L ^ (-E)) :=
          mul_le_mul_of_nonneg_right hdenCompare (by positivity)
      _ = R * y⁻¹ := by
        dsimp [R]
        field_simp
  have hRIntContinuous : ContinuousOn (fun y : ℝ => R * y⁻¹)
      (Set.Icc (n : ℝ) (m : ℝ)) := by
    intro y hy
    have hypos : y ≠ 0 := by linarith [hnOne, hy.1]
    fun_prop (disch := assumption)
  have hRIntIntegrable :
      IntegrableOn (fun y : ℝ => R * y⁻¹) (Set.Icc (n : ℝ) (m : ℝ)) := by
    exact hRIntContinuous.integrableOn_Icc (μ := volume)
  have hIntLe :
      (∫ y in (n : ℝ)..(m : ℝ), ‖deriv weight y * partialTheta y‖) ≤
        ∫ y in (n : ℝ)..(m : ℝ), R * y⁻¹ :=
    intervalIntegral.integral_mono_on hnmReal
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hnmReal).2 hNormIntegrable)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hnmReal).2 hRIntIntegrable)
      hIntPointwise
  have hLogRatio : Real.log ((m : ℝ) / (n : ℝ)) ≤ C * L := by
    have hnCastPos : 0 < (n : ℝ) := by linarith [hnOne]
    have hnCastOne : 1 ≤ (n : ℝ) := hnOne
    have hmNonneg : 0 ≤ (m : ℝ) := by linarith [hmOne]
    have hratio : (m : ℝ) / (n : ℝ) ≤ (m : ℝ) := by
      apply (div_le_iff₀ hnCastPos).2
      nlinarith [mul_le_mul_of_nonneg_left hnCastOne hmNonneg]
    have hratioPos : 0 < (m : ℝ) / (n : ℝ) := by positivity
    have hhiPos : 0 < hi := by linarith [hmPos, hmLeHi]
    calc
      Real.log ((m : ℝ) / (n : ℝ)) ≤ Real.log (m : ℝ) :=
        Real.log_le_log hratioPos hratio
      _ ≤ Real.log hi := Real.log_le_log hmPos hmLeHi
      _ ≤ C * L := by
        calc
          Real.log hi ≤ Real.log (x ^ C) := Real.log_le_log hhiPos hhi
          _ = C * L := by simp [L, Real.log_rpow hxpos]
  have hIntNorm :
      ‖∫ y in (n : ℝ)..(m : ℝ), deriv weight y * partialTheta y‖ ≤ R * (C * L) := by
    calc
      _ ≤ ∫ y in (n : ℝ)..(m : ℝ), ‖deriv weight y * partialTheta y‖ :=
        intervalIntegral.norm_integral_le_integral_norm hnmReal
      _ ≤ ∫ y in (n : ℝ)..(m : ℝ), R * y⁻¹ := hIntLe
      _ = R * Real.log ((m : ℝ) / (n : ℝ)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by linarith [hnOne]) hmPos]
      _ ≤ R * (C * L) := mul_le_mul_of_nonneg_left hLogRatio hRnonneg
  have hPlo : partialTheta (n : ℝ) = 0 := by
    rw [hPrefix (n : ℝ) le_rfl]
    simp
  have hPhi : partialTheta (m : ℝ) =
      Erdos821.DivisorHarmonic.thetaCharacterPrefix (m : ℝ) χ -
        Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ :=
    hPrefix (m : ℝ) (by exact_mod_cast hnm)
  have hPhiNorm : ‖partialTheta (m : ℝ)‖ ≤ 2 * M * (m : ℝ) * L ^ (-E) :=
    hPrefixNorm (m : ℝ) (by exact_mod_cast hnm)
  have hWeightNorm : ‖weight (m : ℝ)‖ ≤ 1 / (m : ℝ) := by
    have hmLog : 1 ≤ Real.log (m : ℝ) := hInvLog (m : ℝ) (by exact_mod_cast hnm)
    have hmLogPos : 0 < Real.log (m : ℝ) := by linarith
    have hmellin : ‖mellin (m : ℝ) t‖ = 1 := by
      have harg :
          Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ) =
            Complex.I * (t : ℂ) * Complex.log (m : ℂ) := by
        exact congrArg (fun z : ℂ => Complex.I * (t : ℂ) * z)
          (Complex.ofReal_log (by positivity : 0 ≤ (m : ℝ)))
      have hRe : (Complex.I * (t : ℂ) * Complex.log (m : ℂ)).re = 0 := by
        rw [Complex.mul_re]
        simp [Complex.mul_re, Complex.mul_im, Complex.log_im, Complex.natCast_arg]
      calc
        ‖mellin (m : ℝ) t‖ =
            Real.exp ((Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)).re) := by
              rw [Erdos821.Blueprint.Analytic.mellin, Complex.norm_exp]
        _ = Real.exp ((Complex.I * (t : ℂ) * Complex.log (m : ℂ)).re) := by rw [harg]
        _ = 1 := by rw [hRe]; simp
    have hmCast : ‖(m : ℂ)‖ = (m : ℝ) := by simp
    have hlogCast : ‖(Real.log (m : ℝ) : ℂ)‖ = Real.log (m : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmLogPos]
    have hlogInv : 1 / Real.log (m : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hmLogPos).2
      linarith
    calc
      ‖weight (m : ℝ)‖ =
          (1 / (m : ℝ)) * (1 / Real.log (m : ℝ)) := by
            change ‖mellin (m : ℝ) t * (m : ℂ)⁻¹ *
              (Real.log (m : ℝ) : ℂ)⁻¹‖ = _
            rw [norm_mul, norm_mul, hmellin, norm_inv, hmCast, norm_inv, hlogCast]
            simp [one_div]
      _ ≤ (1 / (m : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hlogInv (by positivity)
      _ = 1 / (m : ℝ) := by ring
  have hAbel :=
    sum_mul_eq_sub_sub_integral_mul' (c := coeff) hnm hwDiff hderivIntegrable
  have hsumM :
      (∑ k ∈ Finset.Icc 0 m, coeff k) = partialTheta (m : ℝ) := by
    simp [partialTheta]
  have hsumN :
      (∑ k ∈ Finset.Icc 0 n, coeff k) = partialTheta (n : ℝ) := by
    simp [partialTheta]
  have hSetIntegralNorm :
      ‖∫ y in Set.Ioc (n : ℝ) (m : ℝ), deriv weight y * partialTheta y‖ ≤
        R * (C * L) := by
    rw [← intervalIntegral.integral_of_le hnmReal]
    exact hIntNorm
  have hAbelBound :
      ‖∑ k ∈ Finset.Ioc n m, weight (k : ℝ) * coeff k‖ ≤
        (2 + 6 * C) * M * L ^ (-A) := by
    rw [hAbel, hsumM, hsumN, hPlo]
    simp only [mul_zero, sub_zero]
    calc
      ‖weight (m : ℝ) * partialTheta (m : ℝ) -
          ∫ y in Set.Ioc (n : ℝ) (m : ℝ), deriv weight y * partialTheta y‖ ≤
          ‖weight (m : ℝ) * partialTheta (m : ℝ)‖ +
            ‖∫ y in Set.Ioc (n : ℝ) (m : ℝ), deriv weight y * partialTheta y‖ := norm_sub_le _ _
      _ ≤ (2 * M * L ^ (-E)) + R * (C * L) := by
        have hend : ‖weight (m : ℝ) * partialTheta (m : ℝ)‖ ≤ 2 * M * L ^ (-E) := by
          have hmne : (m : ℝ) ≠ 0 := hmPos.ne'
          calc
            _ = ‖weight (m : ℝ)‖ * ‖partialTheta (m : ℝ)‖ := norm_mul _ _
            _ ≤ (1 / (m : ℝ)) * (2 * M * (m : ℝ) * L ^ (-E)) :=
              mul_le_mul hWeightNorm hPhiNorm (norm_nonneg _) (by positivity)
            _ = 2 * M * L ^ (-E) * ((m : ℝ)⁻¹ * (m : ℝ)) := by ring
            _ = 2 * M * L ^ (-E) := by rw [inv_mul_cancel₀ hmne, mul_one]
        exact add_le_add hend hSetIntegralNorm
      _ ≤ (2 + 6 * C) * M * L ^ (-A) := by
        dsimp [R]
        have hLB : 1 ≤ L ^ B := by
          calc
            1 = L ^ (0 : ℝ) := by simp
            _ ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hLone' (by linarith)
        have htAbs : |t| + 2 ≤ 3 * L ^ B := by
          have ht' : |t| ≤ L ^ B := ht
          linarith
        have hExpE : B + 1 - E = -A - 1 := by dsimp [E]; ring
        have hExpEndpoint : -E ≤ -A := by dsimp [E]; linarith
        have hExpInt : B + 1 - E ≤ -A := by rw [hExpE]; linarith
        have hEndpoint : 2 * M * L ^ (-E) ≤ 2 * M * L ^ (-A) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hLone' hExpEndpoint) (by positivity)
        have hIntegral :
            (2 * M * (|t| + 2) * L ^ (-E)) * (C * L) ≤
              6 * M * C * L ^ (B + 1 - E) := by
          calc
            _ ≤ (2 * M * (3 * L ^ B) * L ^ (-E)) * (C * L) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left htAbs (by positivity))
                  (Real.rpow_nonneg hLpos.le _)) (by positivity)
            _ = 6 * M * C * L ^ (B + 1 - E) := by
              have hpow : L ^ B * L ^ (-E) * L = L ^ (B + 1 - E) := by
                have hLpowOne : L ^ (1 : ℝ) = L := Real.rpow_one L
                calc
                  _ = L ^ B * (L ^ (-E) * L ^ (1 : ℝ)) := by
                    conv_rhs => rw [hLpowOne]
                    ring
                  _ = L ^ B * L ^ (-E + 1) := by rw [← Real.rpow_add hLpos]
                  _ = L ^ (B + (-E + 1)) := by rw [← Real.rpow_add hLpos]
                  _ = L ^ (B + 1 - E) := by congr 1; ring
              calc
                _ = 6 * M * C * (L ^ B * L ^ (-E) * L) := by ring
                _ = 6 * M * C * L ^ (B + 1 - E) := by rw [hpow]
        calc
          2 * M * L ^ (-E) + (2 * M * (|t| + 2) * L ^ (-E)) * (C * L) ≤
              2 * M * L ^ (-A) + 6 * M * C * L ^ (B + 1 - E) := add_le_add hEndpoint hIntegral
          _ ≤ 2 * M * L ^ (-A) + 6 * M * C * L ^ (-A) := by
                exact add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hLone' hExpInt) (by positivity))
          _ = (2 + 6 * C) * M * L ^ (-A) := by ring
  rw [hWeightedEq]
  exact hAbelBound

end Erdos821.Blueprint
end

section
open Filter
namespace Erdos821.S34Core
open Blueprint Blueprint.Analytic
def CharacterCellTask: Prop :=
  HarmonicCharacters → ∀ (P : Geometry) (m : ℕ) (qexp D : ℝ),
    0 < qexp → 0 < D → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop,
      ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ (Q : ℕ) (h : ℝ) (j : ℤ) (χ ψ : CharacterIndex Q),
        (Q : ℝ) ≤ L x ^ qexp → 0 < h → χ ∈ primitiveCharacters Q →
        ψ ∈ primitiveCharacters Q → χ ≠ ψ →
        ‖expect G k (fun z => if cell h (product G k z) = j then
          star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤
          K * L x ^ (-D)
end Erdos821.S34Core
end

section
open scoped BigOperators Classical ComplexConjugate
namespace Erdos821.P4Frame
noncomputable section
def frameCellMass {α κ: Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (j : κ) : ℝ :=
  ∑ x, if cell x = j then w x else 0
def frameCellKernel {α κ γ: Type*} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ) (D X : α) : ℂ :=
  if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
    (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
  else 0
def frameCellApply {α κ γ: Type*} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ)
    (f : α → ℂ) (X : α) : ℂ :=
  ∑ D, (w D : ℂ) * frameCellKernel w cell χ ξ D X * f D
def weightedFrameNorm {α: Type*} [Fintype α] (w: α → ℝ) (f: α → ℂ): ℝ :=
  Real.sqrt (∑ x, w x * ‖f x‖ ^ 2)
def CellFrameTask: Prop :=
  ∀ (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ),
    (∀ x, 0 ≤ w x) → (∀ c x, ‖χ c x‖ ≤ 1) → 0 < ξ → 0 ≤ δ →
    (∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) →
    ∀ f : α → ℂ,
      weightedFrameNorm w (frameCellApply w cell χ ξ f) ≤
        (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f
end
noncomputable section
variable {α κ γ: Type*} [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
def cellCoeff (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (f: α → ℂ)
    (j : κ) (c : γ) : ℂ :=
  ∑ D, if cell D = j then (w D : ℂ) * star (χ c D) * f D else 0
omit [Fintype κ] in
lemma mass_nonneg (w: α → ℝ) (cell: α → κ) (hw: ∀ x, 0 ≤ w x) (j: κ) :
    0 ≤ frameCellMass w cell j := by
  unfold frameCellMass
  apply Finset.sum_nonneg
  intro x _
  by_cases h : cell x = j <;> simp [h, hw x]
omit [Fintype κ] in
lemma apply_eq_zero_of_lt (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ)
    (ξ : ℝ) (f : α → ℂ) (X : α)
    (h : ¬ ξ ≤ frameCellMass w cell (cell X)) :
    frameCellApply w cell χ ξ f X = 0 := by
  unfold frameCellApply frameCellKernel
  apply Finset.sum_eq_zero
  intro D _
  have hD : ¬ (cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X)) := by
    intro hcon
    exact h hcon.2
  simp [hD]
omit [Fintype κ] in
lemma apply_eq_formula_of_le (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ)
    (ξ : ℝ) (f : α → ℂ) (X : α)
    (h : ξ ≤ frameCellMass w cell (cell X)) :
    frameCellApply w cell χ ξ f X =
      (frameCellMass w cell (cell X) : ℂ)⁻¹ *
        ∑ c, cellCoeff w cell χ f (cell X) c * χ c X := by
  classical
  unfold frameCellApply frameCellKernel cellCoeff
  have hker : ∀ D : α,
      (if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
        (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
        else 0)
      = if cell D = cell X then
        (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
        else 0 := by
    intro D
    by_cases hD : cell D = cell X
    · simp [hD, h]
    · simp [hD]
  simp_rw [hker]
  have hexpand : ∀ D : α,
      (w D : ℂ) *
        (if cell D = cell X then
          (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
          else 0) * f D
      = (frameCellMass w cell (cell X) : ℂ)⁻¹ *
        ∑ c, (if cell D = cell X then (w D : ℂ) * star (χ c D) * f D else 0) *
          χ c X := by
    intro D
    by_cases hD : cell D = cell X
    · simp only [hD, ite_true]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    · simp [hD]
  simp_rw [hexpand]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
def cellVec (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (j: κ) (c: γ) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun x => if cell x = j then ((Real.sqrt (w x) : ℝ) : ℂ) * χ c x else 0)
def cellU (w: α → ℝ) (cell: α → κ) (f: α → ℂ) (j: κ) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun x => if cell x = j then ((Real.sqrt (w x) : ℝ) : ℂ) * f x else 0)
omit [Fintype α] in
lemma sqrt_mul_self_complex (w: α → ℝ) (hw: ∀ x, 0 ≤ w x) (x: α) :
    ((Real.sqrt (w x) : ℝ) : ℂ) * ((Real.sqrt (w x) : ℝ) : ℂ) = (w x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw x)]
omit [Fintype α] in
lemma star_sqrt_complex (x: α) (w: α → ℝ) :
    star (((Real.sqrt (w x) : ℝ) : ℂ)) = ((Real.sqrt (w x) : ℝ) : ℂ) := by
  simp
omit [Fintype κ] [Fintype γ] in
lemma inner_cellVec (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) (c d : γ) :
    inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d) =
      ∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0 := by
  classical
  unfold cellVec
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [hx, ite_true]
    rw [RCLike.inner_apply']
    have hsq := sqrt_mul_self_complex w hw x
    have hstar := star_sqrt_complex x w
    have hconj : conj (((Real.sqrt (w x) : ℝ) : ℂ) * χ c x) =
        ((Real.sqrt (w x) : ℝ) : ℂ) * star (χ c x) := by
      rw [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    rw [hconj]
    calc ((Real.sqrt (w x) : ℝ) : ℂ) * star (χ c x) *
            (((Real.sqrt (w x) : ℝ) : ℂ) * χ d x)
        = (((Real.sqrt (w x) : ℝ) : ℂ) * ((Real.sqrt (w x) : ℝ) : ℂ)) *
            (star (χ c x) * χ d x) := by ring
      _ = (w x : ℂ) * star (χ c x) * χ d x := by rw [hsq]; ring
  · simp [hx]
omit [Fintype κ] [Fintype γ] in
lemma inner_cellU (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (f: α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) (c : γ) :
    inner ℂ (cellVec w cell χ j c) (cellU w cell f j) = cellCoeff w cell χ f j c := by
  classical
  unfold cellVec cellU cellCoeff
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [hx, ite_true]
    rw [RCLike.inner_apply']
    have hsq := sqrt_mul_self_complex w hw x
    have hstar := star_sqrt_complex x w
    have hconj : conj (((Real.sqrt (w x) : ℝ) : ℂ) * χ c x) =
        ((Real.sqrt (w x) : ℝ) : ℂ) * star (χ c x) := by
      rw [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    rw [hconj]
    calc ((Real.sqrt (w x) : ℝ) : ℂ) * star (χ c x) *
            (((Real.sqrt (w x) : ℝ) : ℂ) * f x)
        = (((Real.sqrt (w x) : ℝ) : ℂ) * ((Real.sqrt (w x) : ℝ) : ℂ)) *
            (star (χ c x) * f x) := by ring
      _ = (w x : ℂ) * star (χ c x) * f x := by rw [hsq]; ring
  · rw [ite_eq_right hx]
    simp only
    simp [hx]
omit [Fintype κ] in
lemma norm_cellU_sq (w: α → ℝ) (cell: α → κ) (f: α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) :
    ‖cellU w cell f j‖ ^ 2 =
      ∑ x, if cell x = j then w x * ‖f x‖ ^ 2 else 0 := by
  classical
  have h : ‖cellU w cell f j‖ ^ 2 = ∑ x, ‖cellU w cell f j x‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [cellU, hx, ite_true, PiLp.toLp_apply]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (w x) := Real.sqrt_nonneg _
    have hnorm_sqrt : ‖(((Real.sqrt (w x) : ℝ) : ℂ))‖ = Real.sqrt (w x) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg]
    rw [norm_mul, hnorm_sqrt, mul_pow, Real.sq_sqrt (hw x)]
  · simp [cellU, hx, PiLp.toLp_apply]
omit [Fintype κ] [Fintype γ] in
lemma inner_diag_le (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (j : κ) (c : γ) :
    ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j c)‖ ≤
      frameCellMass w cell j := by
  classical
  rw [inner_cellVec w cell χ hw j c c]
  calc ‖∑ x, (if cell x = j then (w x : ℂ) * star (χ c x) * χ c x else 0)‖
      ≤ ∑ x, ‖(if cell x = j then (w x : ℂ) * star (χ c x) * χ c x else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x, (if cell x = j then w x else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : cell x = j
        · simp only [hx, ite_true]
          have h1 : ‖(((w x : ℝ)) : ℂ)‖ = w x := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x)]
          have hstar_norm : ‖star (χ c x)‖ = ‖χ c x‖ := by simp
          have hχ1 : ‖χ c x‖ ≤ 1 := hχ c x
          have hnn : 0 ≤ ‖χ c x‖ := norm_nonneg _
          have hprod : ‖χ c x‖ * ‖χ c x‖ ≤ 1 := by
            calc ‖χ c x‖ * ‖χ c x‖ ≤ 1 * 1 :=
                  mul_le_mul hχ1 hχ1 hnn zero_le_one
              _ = 1 := one_mul 1
          calc ‖(w x : ℂ) * star (χ c x) * χ c x‖
              = ‖(((w x : ℝ)) : ℂ)‖ * ‖star (χ c x)‖ * ‖χ c x‖ := by
                simp
            _ = w x * (‖χ c x‖ * ‖χ c x‖) := by rw [h1, hstar_norm]; ring
            _ ≤ w x * 1 := by
                apply mul_le_mul_of_nonneg_left hprod (hw x)
            _ = w x := mul_one _
        · simp [hx]
    _ = frameCellMass w cell j := rfl
omit [Fintype κ] in
lemma row_sum_le (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (j : κ)
    (hoff : ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ)
    (c : γ) :
    ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
      frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
  classical
  have hdiag : ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j c)‖ ≤
      frameCellMass w cell j :=
    inner_diag_le w cell χ hw hχ j c
  have hoff' : ∀ d ∈ Finset.univ.erase c,
      ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤ δ := by
    intro d hd
    have hne : c ≠ d := by
      intro heq
      have hmem := Finset.mem_erase.mp hd
      exact hmem.1 heq.symm
    have hne' : c ≠ d := hne
    rw [inner_cellVec w cell χ hw j c d]
    exact hoff c d hne'
  have hsplit : ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ =
      ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j c)‖ +
        ∑ d ∈ Finset.univ.erase c,
          ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ := by
    have h := Finset.add_sum_erase (Finset.univ : Finset γ)
      (fun d => ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖)
      (Finset.mem_univ c)
    linarith [h]
  rw [hsplit]
  have herase_le : ∑ d ∈ Finset.univ.erase c,
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
      ((Finset.univ.erase c).card : ℝ) * δ := by
    calc ∑ d ∈ Finset.univ.erase c,
            ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖
        ≤ ∑ _d ∈ Finset.univ.erase c, δ :=
          Finset.sum_le_sum hoff'
      _ = ((Finset.univ.erase c).card : ℝ) * δ := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((Finset.univ.erase c).card : ℝ) ≤ (Fintype.card γ : ℝ) := by
    have hle : (Finset.univ.erase c).card ≤ (Finset.univ : Finset γ).card :=
      Finset.card_le_card (Finset.erase_subset _ _)
    have heq : (Finset.univ : Finset γ).card = Fintype.card γ :=
      Finset.card_univ
    rw [heq] at hle
    exact_mod_cast hle
  have herase_le2 : ((Finset.univ.erase c).card : ℝ) * δ ≤
      (Fintype.card γ : ℝ) * δ :=
    mul_le_mul_of_nonneg_right hcard_le hδ
  linarith [hdiag, herase_le, herase_le2]
def synthVec (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (f: α → ℂ)
    (j : κ) : EuclideanSpace ℂ α :=
  ∑ c ∈ (Finset.univ : Finset γ),
    (cellCoeff w cell χ f j c) • cellVec w cell χ j c
omit [Fintype κ] in
lemma norm_synth_le (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (f: α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (j : κ)
    (hoff : ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) :
    ‖synthVec w cell χ f j‖ ^ 2 ≤
      (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) *
        ∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2 := by
  classical
  have hB : 0 ≤ frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    have hM := mass_nonneg w cell hw j
    have hcard : 0 ≤ (Fintype.card γ : ℝ) * δ := by
      apply mul_nonneg
      · exact_mod_cast Nat.zero_le _
      · exact hδ
    linarith
  have hrows : ∀ c ∈ (Finset.univ : Finset γ),
      ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
        frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    intro c _
    exact row_sum_le w cell χ hw hχ δ hδ j hoff c
  have hgram := OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram
    (Finset.univ : Finset γ) (cellVec w cell χ j)
    (fun c => cellCoeff w cell χ f j c)
  have hdef : (∑ i ∈ (Finset.univ : Finset γ),
      (cellCoeff w cell χ f j i) • cellVec w cell χ j i) =
      synthVec w cell χ f j := rfl
  rw [hdef] at hgram
  calc ‖synthVec w cell χ f j‖ ^ 2
      ≤ ∑ c ∈ (Finset.univ : Finset γ),
          ‖cellCoeff w cell χ f j c‖ ^ 2 *
            (∑ d ∈ (Finset.univ : Finset γ),
              ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖) := hgram
    _ ≤ ∑ c ∈ (Finset.univ : Finset γ),
          ‖cellCoeff w cell χ f j c‖ ^ 2 *
            (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) := by
        apply Finset.sum_le_sum
        intro c hc
        apply mul_le_mul_of_nonneg_left (hrows c hc) (sq_nonneg _)
    _ = (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) *
          ∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]
omit [Fintype κ] in
lemma coeff_energy_le (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (f: α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (j : κ)
    (hoff : ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) :
    ∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2 ≤
      (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) *
        ‖cellU w cell f j‖ ^ 2 := by
  classical
  have hB : 0 ≤ frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    have hM := mass_nonneg w cell hw j
    have hcard : 0 ≤ (Fintype.card γ : ℝ) * δ := by
      apply mul_nonneg
      · exact_mod_cast Nat.zero_le _
      · exact hδ
    linarith
  have hrows : ∀ c ∈ (Finset.univ : Finset γ),
      ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
        frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    intro c _
    exact row_sum_le w cell χ hw hχ δ hδ j hoff c
  have hlarge := OAI.LargePrimeGaps.gram_large_sieve
    (Finset.univ : Finset γ) (cellVec w cell χ j) hB hrows (cellU w cell f j)
  have heq : ∀ c : γ, ‖inner ℂ (cellVec w cell χ j c) (cellU w cell f j)‖ ^ 2 =
      ‖cellCoeff w cell χ f j c‖ ^ 2 := by
    intro c
    rw [inner_cellU w cell χ f hw j c]
  simp_rw [heq] at hlarge
  exact hlarge
omit [Fintype κ] in
lemma synth_apply (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (f: α → ℂ)
    (j : κ) (X : α) :
    (synthVec w cell χ f j) X =
      if cell X = j then ((Real.sqrt (w X) : ℝ) : ℂ) *
        (∑ c, cellCoeff w cell χ f j c * χ c X) else 0 := by
  classical
  unfold synthVec cellVec
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : cell X = j
  · simp only [hx, ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  · simp [hx]
omit [Fintype κ] in
lemma norm_synth_sq (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (f: α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) :
    ‖synthVec w cell χ f j‖ ^ 2 =
      ∑ X, if cell X = j then
        w X * ‖∑ c, cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0 := by
  classical
  have h : ‖synthVec w cell χ f j‖ ^ 2 =
      ∑ X, ‖(synthVec w cell χ f j) X‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [h]
  apply Finset.sum_congr rfl
  intro X _
  rw [synth_apply w cell χ f j X]
  by_cases hx : cell X = j
  · simp only [hx, ite_true]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (w X) := Real.sqrt_nonneg _
    have hnorm_sqrt : ‖(((Real.sqrt (w X) : ℝ) : ℂ))‖ = Real.sqrt (w X) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg]
    rw [norm_mul, hnorm_sqrt, mul_pow, Real.sq_sqrt (hw X)]
  · simp [hx]
omit [Fintype κ] in
lemma per_cell_le (w: α → ℝ) (cell: α → κ) (χ: γ → α → ℂ) (f: α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1)
    (ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hoff : ∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ)
    (j : κ) (hMj : ξ ≤ frameCellMass w cell j) :
    (∑ X, if cell X = j then
      w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0) ≤
      (1 + (Fintype.card γ : ℝ) * δ / ξ) ^ 2 *
        (∑ X, if cell X = j then w X * ‖f X‖ ^ 2 else 0) := by
  classical
  set M := frameCellMass w cell j with hMdef
  set B : ℝ := M + (Fintype.card γ : ℝ) * δ with hBdef
  set C : ℝ := 1 + (Fintype.card γ : ℝ) * δ / ξ with hCdef
  have hMpos : 0 < M := lt_of_lt_of_le hξ hMj
  have hMnonneg : 0 ≤ M := le_of_lt hMpos
  have hcard_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := by
    apply mul_nonneg
    · exact_mod_cast Nat.zero_le _
    · exact hδ
  have hBnonneg : 0 ≤ B := by simp [hBdef]; linarith
  have hEj_nonneg : 0 ≤ ∑ X, if cell X = j then w X * ‖f X‖ ^ 2 else 0 := by
    apply Finset.sum_nonneg
    intro X _
    by_cases hx : cell X = j
    · simp only [hx, ite_true]
      apply mul_nonneg (hw X) (sq_nonneg _)
    · simp [hx]
  have hoff_j : ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ :=
    hoff j hMj
  have hsynth : ‖synthVec w cell χ f j‖ ^ 2 ≤ B ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
    have h1 := norm_synth_le w cell χ f hw hχ δ hδ j hoff_j
    have h2 := coeff_energy_le w cell χ f hw hχ δ hδ j hoff_j
    have hu2 := norm_cellU_sq w cell f hw j
    rw [← hBdef] at h1 h2
    calc ‖synthVec w cell χ f j‖ ^ 2
        ≤ B * (∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2) := h1
      _ ≤ B * (B * ‖cellU w cell f j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hBnonneg
      _ = B ^ 2 * ‖cellU w cell f j‖ ^ 2 := by ring
  have hu_eq : ‖cellU w cell f j‖ ^ 2 =
      ∑ X, if cell X = j then w X * ‖f X‖ ^ 2 else 0 :=
    norm_cellU_sq w cell f hw j
  have hsynth_eq : ‖synthVec w cell χ f j‖ ^ 2 =
      ∑ X, if cell X = j then
        w X * ‖∑ c, cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0 :=
    norm_synth_sq w cell χ f hw j
  have hMne : (M : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hMpos
  have hnorm_inv : ‖((M : ℝ) : ℂ)⁻¹‖ = M⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  have hE_eq : (∑ X, if cell X = j then
      w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0) =
      (M ^ 2)⁻¹ * (∑ X, if cell X = j then
        w X * ‖∑ c, cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    by_cases hx : cell X = j
    · simp only [hx, ite_true]
      have hMX : frameCellMass w cell (cell X) = M := by
        simp [hMdef, hx]
      have hle : ξ ≤ frameCellMass w cell (cell X) := by
        rw [hMX]; exact hMj
      have hTf := apply_eq_formula_of_le w cell χ ξ f X hle
      have hcoeff : ∀ c : γ, cellCoeff w cell χ f (cell X) c =
          cellCoeff w cell χ f j c := by
        intro c
        simp [hx]
      rw [hTf]
      simp_rw [hcoeff]
      rw [hMX]
      have hS : ∀ S : ℂ, w X * ‖((M : ℝ) : ℂ)⁻¹ * S‖ ^ 2 =
          (M ^ 2)⁻¹ * (w X * ‖S‖ ^ 2) := by
        intro S
        rw [norm_mul, hnorm_inv, mul_pow, inv_pow]
        ring
      exact hS _
    · simp [hx]
  rw [hE_eq, ← hsynth_eq, ← hu_eq]
  have hBM_le : B / M ≤ C := by
    simp only [hBdef, hCdef]
    have ha_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := hcard_nonneg
    have h1div : (1 : ℝ) / M ≤ 1 / ξ :=
      one_div_le_one_div_of_le hξ hMj
    have hdiv : (Fintype.card γ : ℝ) * δ / M ≤
        (Fintype.card γ : ℝ) * δ / ξ := by
      gcongr
    have hBM : (M + (Fintype.card γ : ℝ) * δ) / M =
        1 + (Fintype.card γ : ℝ) * δ / M := by
      field_simp
    rw [hBM]
    linarith [hdiv]
  have hBM_nonneg : 0 ≤ B / M := div_nonneg hBnonneg (le_of_lt hMpos)
  have hC_nonneg : 0 ≤ C := by
    simp only [hCdef]
    have : 0 ≤ (Fintype.card γ : ℝ) * δ / ξ := by
      apply div_nonneg hcard_nonneg (le_of_lt hξ)
    linarith
  have hsq_le : (B / M) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ hBM_nonneg hBM_le 2
  have hmain : (M ^ 2)⁻¹ * ‖synthVec w cell χ f j‖ ^ 2 ≤
      C ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
    have h1 : (M ^ 2)⁻¹ * ‖synthVec w cell χ f j‖ ^ 2 ≤
        (M ^ 2)⁻¹ * (B ^ 2 * ‖cellU w cell f j‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left hsynth (by positivity)
    have h2 : (M ^ 2)⁻¹ * (B ^ 2 * ‖cellU w cell f j‖ ^ 2) =
        (B / M) ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
      rw [div_pow]
      field_simp
    rw [h2] at h1
    calc (M ^ 2)⁻¹ * ‖synthVec w cell χ f j‖ ^ 2
        ≤ (B / M) ^ 2 * ‖cellU w cell f j‖ ^ 2 := h1
      _ ≤ C ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact hmain
theorem CellFrameTask_proof: CellFrameTask := by
  classical
  intro α κ γ _ _ _ _ w cell χ ξ δ hw hχ hξ hδ hoff f
  unfold weightedFrameNorm
  set C : ℝ := 1 + (Fintype.card γ : ℝ) * δ / ξ with hCdef
  have hcard_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := by
    apply mul_nonneg
    · exact_mod_cast Nat.zero_le _
    · exact hδ
  have hCdiv_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ / ξ :=
    div_nonneg hcard_nonneg (le_of_lt hξ)
  have hC_nonneg : 0 ≤ C := by simp [hCdef]; linarith
  have hC_sq_nonneg : 0 ≤ C ^ 2 := sq_nonneg _
  have hpart : ∀ g : α → ℝ,
      (∑ j : κ, ∑ X : α, (if cell X = j then g X else 0)) = ∑ X, g X := by
    intro g
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    have hsingle : (∑ j : κ, (if cell X = j then g X else 0)) = g X := by
      calc (∑ j : κ, (if cell X = j then g X else 0))
          = (∑ j ∈ (Finset.univ : Finset κ), (if cell X = j then g X else 0)) :=
            rfl
        _ = (if cell X = cell X then g X else 0) :=
            Finset.sum_eq_single (cell X)
              (fun b _ hb => by
                have hne : ¬ (cell X = b) := fun heq => hb heq.symm
                simp [hne])
              (fun hmem => absurd (Finset.mem_univ _) hmem)
        _ = g X := ite_eq_left rfl
    exact hsingle
  have hE_part : (∑ j : κ, ∑ X : α, (if cell X = j then w X * ‖f X‖ ^ 2 else 0))
      = ∑ X, w X * ‖f X‖ ^ 2 := hpart _
  have hE'_part : (∑ j : κ, ∑ X : α,
      (if cell X = j then w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0))
      = ∑ X, w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 := hpart _
  have hcell : ∀ j : κ,
      (∑ X : α, (if cell X = j then
        w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0)) ≤
        C ^ 2 * (∑ X : α, (if cell X = j then w X * ‖f X‖ ^ 2 else 0)) := by
    intro j
    by_cases hMj : ξ ≤ frameCellMass w cell j
    · have hle := per_cell_le w cell χ f hw hχ ξ δ hξ hδ hoff j hMj
      simp only [hCdef] at hle ⊢
      exact hle
    ·
      have hzero : (∑ X : α, (if cell X = j then
          w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro X _
        by_cases hx : cell X = j
        · simp only [hx, ite_true]
          have hMX : frameCellMass w cell (cell X) = frameCellMass w cell j := by
            simp [hx]
          have hlt : ¬ ξ ≤ frameCellMass w cell (cell X) := by
            rw [hMX]; exact hMj
          have hTf0 := apply_eq_zero_of_lt w cell χ ξ f X hlt
          simp [hTf0]
        · simp [hx]
      rw [hzero]
      apply mul_nonneg (sq_nonneg _)
      apply Finset.sum_nonneg
      intro X _
      by_cases hx : cell X = j
      · simp only [hx, ite_true]
        apply mul_nonneg (hw X) (sq_nonneg _)
      · simp [hx]
  have htotal : (∑ X, w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2) ≤
      C ^ 2 * (∑ X, w X * ‖f X‖ ^ 2) := by
    rw [← hE'_part, ← hE_part, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact hcell j
  have hsqrt : Real.sqrt (∑ X, w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2) ≤
      C * Real.sqrt (∑ X, w X * ‖f X‖ ^ 2) := by
    have hE_nonneg : 0 ≤ ∑ X, w X * ‖f X‖ ^ 2 := by
      apply Finset.sum_nonneg
      intro X _
      apply mul_nonneg (hw X) (sq_nonneg _)
    have hC2E : C * Real.sqrt (∑ X, w X * ‖f X‖ ^ 2) =
        Real.sqrt (C ^ 2 * (∑ X, w X * ‖f X‖ ^ 2)) := by
      rw [Real.sqrt_mul hC_sq_nonneg, Real.sqrt_sq hC_nonneg]
    rw [hC2E]
    exact Real.sqrt_le_sqrt htotal
  simpa [hCdef] using hsqrt
example : CellFrameTask := CellFrameTask_proof
end
end Erdos821.P4Frame
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
def frameCellMass {α κ: Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (j : κ) : ℝ :=
  ∑ x, if cell x = j then w x else 0
def frameCellKernel {α κ γ: Type*} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ) (D X : α) : ℂ :=
  if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
    (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
  else 0
def frameCellApply {α κ γ: Type*} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ)
    (f : α → ℂ) (X : α) : ℂ :=
  ∑ D, (w D : ℂ) * frameCellKernel w cell χ ξ D X * f D
def weightedFrameNorm {α: Type*} [Fintype α] (w: α → ℝ) (f: α → ℂ): ℝ :=
  Real.sqrt (∑ x, w x * ‖f x‖ ^ 2)
def CellFrameTask: Prop :=
  ∀ (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ),
    (∀ x, 0 ≤ w x) → (∀ c x, ‖χ c x‖ ≤ 1) → 0 < ξ → 0 ≤ δ →
    (∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) →
    ∀ f : α → ℂ,
      weightedFrameNorm w (frameCellApply w cell χ ξ f) ≤
        (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f
end
end Erdos821.S34Core
end

section
open scoped BigOperators
namespace Erdos821.P4Char
open Blueprint.Analytic
noncomputable section
open scoped Classical
def PrimitiveCharacterTask: Prop :=
  (∀ Q : ℕ, (primitiveCharacters Q).card ≤ Q ^ 2) ∧
  (∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1)
lemma card_dirichlet_le (m: ℕ) (hm: 0 < m) :
    Fintype.card (DirichletCharacter ℂ m) ≤ m := by
  have : NeZero m := ⟨ne_of_gt hm⟩
  have : NeZero ((Monoid.exponent (ZMod m)ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hcard : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  rw [hcard]
  exact Nat.totient_le m
theorem count_part: ∀ Q: ℕ, (primitiveCharacters Q).card ≤ Q ^ 2 := by
  intro Q
  have hsub : (primitiveCharacters Q).card ≤ Fintype.card (CharacterIndex Q) :=
    Finset.card_le_univ _
  have huniv : Fintype.card (CharacterIndex Q) ≤ ∑ _r : Fin Q, Q := by
    show Fintype.card ((r : Fin Q) × DirichletCharacter ℂ (r.val + 1)) ≤ _
    rw [Fintype.card_sigma]
    apply Finset.sum_le_sum
    intro r _
    calc Fintype.card (DirichletCharacter ℂ (r.val + 1))
        ≤ r.val + 1 := card_dirichlet_le _ (Nat.succ_pos _)
      _ ≤ Q := Nat.succ_le_of_lt r.is_lt
  have hsum : ∑ _r : Fin Q, Q = Q ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, pow_two]
  exact hsub.trans (huniv.trans hsum.le)
theorem norm_part :
    ∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1 := by
  intro Q χ n
  show ‖χ.2 ((n : ℕ) : ZMod (χ.1.val + 1))‖ ≤ 1
  exact DirichletCharacter.norm_le_one _ _
theorem PrimitiveCharacterTask_proof: PrimitiveCharacterTask :=
  ⟨count_part, norm_part⟩
example : PrimitiveCharacterTask := PrimitiveCharacterTask_proof
end
end Erdos821.P4Char
end

section
namespace Erdos821.S34Core
open Blueprint.Analytic
def PrimitiveCharacterTask: Prop :=
  (∀ Q : ℕ, (primitiveCharacters Q).card ≤ Q ^ 2) ∧
  (∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1)
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
theorem primitiveCharacterTask_proof: PrimitiveCharacterTask :=
  Erdos821.P4Char.PrimitiveCharacterTask_proof
end Erdos821.S34Core
namespace Erdos821.Blueprint.Analytic
theorem cell_kernel_sup_proof: Erdos821.Blueprint.Analytic.cell_kernel_sup_statement := by
  intro G k Q h ξ hξ D X
  have hcount := Erdos821.S34Core.primitiveCharacterTask_proof.1 Q
  have hchar := Erdos821.S34Core.primitiveCharacterTask_proof.2
  unfold cellKernel
  split_ifs with hc
  · have hν : 0 < cellMass G k h (cell h X) := hξ.trans_le hc.2
    have hs : ‖∑ χ ∈ primitiveCharacters Q, star (charValue χ D) * charValue χ X‖ ≤ (Q : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ χ ∈ primitiveCharacters Q, ‖star (charValue χ D) * charValue χ X‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ primitiveCharacters Q, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul, norm_star]
          simpa only [one_mul] using mul_le_mul (hchar Q χ D) (hchar Q χ X)
            (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        _ = ((primitiveCharacters Q).card : ℝ) := by simp
        _ ≤ (Q : ℝ) ^ 2 := by exact_mod_cast hcount
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
    calc
      _ ≤ (cellMass G k h (cell h X))⁻¹ * (Q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hν.le)
      _ ≤ ξ⁻¹ * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
        (by simpa only [one_div] using one_div_le_one_div_of_le hξ hc.2) (sq_nonneg _)
      _ = _ := by ring
  · simp only [norm_zero]
    positivity
example : Erdos821.Blueprint.Analytic.cell_kernel_sup_statement := @cell_kernel_sup_proof
end Erdos821.Blueprint.Analytic
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem cellFrameTask_proof: CellFrameTask :=
  Erdos821.P4Frame.CellFrameTask_proof
theorem frame_any_cell {α κ γ: Type} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (c : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ a x, ‖χ a x‖ ≤ 1)
    (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : κ, ξ ≤ frameCellMass w c j → ∀ a b : γ, a ≠ b →
      ‖∑ x, if c x = j then (w x : ℂ) * star (χ a x) * χ b x else 0‖ ≤ δ)
    (f : α → ℂ) :
    weightedFrameNorm w (frameCellApply w c χ ξ f) ≤
      (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f := by
  let cells := Finset.univ.image c
  let c' : α → ↥cells := fun x => ⟨c x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  have heq (x : α) (j : ↥cells) : c' x = j ↔ c x = j.val := Subtype.ext_iff
  have hm (j : ↥cells) : frameCellMass w c' j = frameCellMass w c j.val := by
    simp only [frameCellMass, heq]
  have hk (D X : α) : frameCellKernel w c' χ ξ D X = frameCellKernel w c χ ξ D X := by
    simp only [frameCellKernel, hm, heq]
    rfl
  have hg (j : ↥cells) (hj : ξ ≤ frameCellMass w c' j)
      (a b : γ) (hab : a ≠ b) :
      ‖∑ x, if c' x = j then (w x : ℂ) * star (χ a x) * χ b x else 0‖ ≤ δ := by
    simp only [heq]
    exact hgram j.val (by rwa [hm] at hj) a b hab
  have ht := cellFrameTask_proof α ↥cells γ w c' χ ξ δ hw hχ hξ hδ hg f
  have ha : frameCellApply w c' χ ξ f = frameCellApply w c χ ξ f := by
    funext X
    simp only [frameCellApply, hk]
  rwa [ha] at ht
def cellApply (G: PrimeGroups) (k: Fin G.size → ℕ) (Q: ℕ)
    (h ξ : ℝ) (f : Tuple G k → ℂ) (X : Tuple G k) : ℂ :=
  expect G k (fun D => cellKernel G k Q h ξ (product G k D) (product G k X) * f D)
theorem cell_operator_norm (G: PrimeGroups) (k: Fin G.size → ℕ) (Q: ℕ)
    (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ χ ∈ primitiveCharacters Q, ∀ ψ ∈ primitiveCharacters Q, χ ≠ ψ →
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ)
    (f : Tuple G k → ℂ) :
    tupleNorm G k (cellApply G k Q h ξ f) ≤
      (1 + (Q : ℝ) ^ 2 * δ / ξ) * tupleNorm G k f := by
  let w := tupleWeight G k
  let c := fun z : Tuple G k => cell h (product G k z)
  let χ := fun a : ↥(primitiveCharacters Q) => fun z : Tuple G k =>
    charValue a.val (product G k z)
  have hw (z : Tuple G k) : 0 ≤ w z :=
    Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k z
  have hg (j : ℤ) (hj : ξ ≤ frameCellMass w c j)
      (a b : ↥(primitiveCharacters Q)) (hab : a ≠ b) :
      ‖∑ z, if c z = j then (w z : ℂ) * star (χ a z) * χ b z else 0‖ ≤ δ := by
    have he : a.val ≠ b.val := fun he => hab (Subtype.ext he)
    have ht := hgram j hj a.val a.property b.val b.property he
    simpa only [expect, w, c, χ, mul_ite, mul_zero, mul_assoc] using ht
  have hf := frame_any_cell w c χ ξ δ hw
    (fun a z => primitiveCharacterTask_proof.2 Q a.val (product G k z)) hξ hδ hg f
  have hk (D X : Tuple G k) : frameCellKernel w c χ ξ D X =
      cellKernel G k Q h ξ (product G k D) (product G k X) := by
    unfold frameCellKernel
    change (if cell h (product G k D) = cell h (product G k X) ∧
        ξ ≤ cellMass G k h (cell h (product G k X)) then
      (cellMass G k h (cell h (product G k X)) : ℂ)⁻¹ *
        ∑ a : ↥(primitiveCharacters Q), star (charValue a.val (product G k D)) *
          charValue a.val (product G k X) else 0) = _
    unfold cellKernel
    split_ifs
    · congr 1
      exact Finset.sum_coe_sort (primitiveCharacters Q)
        (fun a => star (charValue a (product G k D)) * charValue a (product G k X))
    · rfl
  have ha : frameCellApply w c χ ξ f = cellApply G k Q h ξ f := by
    funext X
    simp only [frameCellApply, cellApply, expect, hk, w, mul_assoc]
  rw [ha] at hf
  have hc : (Fintype.card ↥(primitiveCharacters Q) : ℝ) ≤ (Q : ℝ) ^ 2 := by
    simpa only [Fintype.card_coe] using (show ((primitiveCharacters Q).card : ℝ) ≤ (Q : ℝ) ^ 2 by
      exact_mod_cast primitiveCharacterTask_proof.1 Q)
  calc
    _ ≤ (1 + (Fintype.card ↥(primitiveCharacters Q) : ℝ) * δ / ξ) * tupleNorm G k f := hf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact add_le_add (le_refl 1)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hξ.le)
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
open Blueprint.Analytic
theorem kernel_log_localization (G: PrimeGroups) (k: Fin G.size → ℕ)
    (Q : ℕ) (h ξ : ℝ) (hh : 0 < h) (D X : ℕ)
    (hne : cellKernel G k Q h ξ D X ≠ 0) :
    |Real.log D - Real.log X| < h := by
  have heq : cell h D = cell h X := by
    unfold cellKernel at hne
    split_ifs at hne with hc
    · exact hc.1
    · exact False.elim (hne rfl)
  have hDlo := Int.floor_le (Real.log D / h)
  have hDhi := Int.lt_floor_add_one (Real.log D / h)
  have hXlo := Int.floor_le (Real.log X / h)
  have hXhi := Int.lt_floor_add_one (Real.log X / h)
  change ⌊Real.log D / h⌋ = ⌊Real.log X / h⌋ at heq
  rw [heq] at hDlo hDhi
  have hDlo' := (le_div_iff₀ hh).mp hDlo
  have hDhi' := (div_lt_iff₀ hh).mp hDhi
  have hXlo' := (le_div_iff₀ hh).mp hXlo
  have hXhi' := (div_lt_iff₀ hh).mp hXhi
  apply abs_lt.mpr
  constructor <;> nlinarith
theorem kernel_l1_bound (G: PrimeGroups) (k: Fin G.size → ℕ)
    (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ) (X : ℕ) :
    (∑ D : Tuple G k, tupleWeight G k D * ‖cellKernel G k Q h ξ (product G k D) X‖) ≤
      (Q : ℝ) ^ 2 := by
  let ν := cellMass G k h (cell h X)
  have hw (D : Tuple G k) : 0 ≤ tupleWeight G k D :=
    Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k D
  by_cases hret : ξ ≤ ν
  · have hν : 0 < ν := hξ.trans_le hret
    have hpoint (D : Tuple G k) :
        ‖cellKernel G k Q h ξ (product G k D) X‖ ≤
          if cell h (product G k D) = cell h X then (Q : ℝ) ^ 2 / ν else 0 := by
      by_cases hm : cell h (product G k D) = cell h X
      · have hk : cellKernel G k Q h ξ (product G k D) X =
            cellKernel G k Q h ν (product G k D) X := by
          simp [cellKernel, hm, show ξ ≤ cellMass G k h (cell h X) from hret, ν]
        rw [ite_eq_left hm, hk]
        exact cell_kernel_sup_proof G k Q h ν hν (product G k D) X
      · simp [cellKernel, hm]
    calc
      _ ≤ ∑ D : Tuple G k, tupleWeight G k D *
          (if cell h (product G k D) = cell h X then (Q : ℝ) ^ 2 / ν else 0) :=
        Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hpoint D) (hw D)
      _ = ((Q : ℝ) ^ 2 / ν) * ν := by
        dsimp [ν, cellMass]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D _
        split_ifs <;> ring
      _ = _ := div_mul_cancel₀ _ hν.ne'
  · have hz (D : Tuple G k) : cellKernel G k Q h ξ (product G k D) X = 0 := by
      simp only [cellKernel]
      simp only [show ¬ ξ ≤ cellMass G k h (cell h X) from hret, and_false, ite_false]
    simp only [hz, norm_zero, mul_zero, Finset.sum_const_zero]
    positivity
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem cellKernel_star (G: PrimeGroups) (k: Fin G.size → ℕ) (Q: ℕ)
    (h ξ : ℝ) (D X : ℕ) :
    star (cellKernel G k Q h ξ D X) = cellKernel G k Q h ξ X D := by
  by_cases hc : cell h D = cell h X
  · unfold cellKernel
    rw [hc]
    simp only [true_and]
    split_ifs
    · simp [mul_comm]
    · simp
  · simp [cellKernel, hc, Ne.symm hc]
def cellTransposeApply (G: PrimeGroups) (k: Fin G.size → ℕ) (Q: ℕ)
    (h ξ : ℝ) (f : Tuple G k → ℂ) (D : Tuple G k) : ℂ :=
  expect G k (fun X => cellKernel G k Q h ξ (product G k D) (product G k X) * f X)
theorem cellTransposeApply_eq (G: PrimeGroups) (k: Fin G.size → ℕ) (Q: ℕ)
    (h ξ : ℝ) (f : Tuple G k → ℂ) :
    cellTransposeApply G k Q h ξ f = fun D => star (cellApply G k Q h ξ (fun X => star (f X)) D) := by
  funext D
  simp only [cellTransposeApply, cellApply, expect, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro X _
  have hs := cellKernel_star G k Q h ξ (product G k X) (product G k D)
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    congrArg (fun z : ℂ => (tupleWeight G k X : ℂ) * z * f X) hs.symm
theorem tupleNorm_star (G: PrimeGroups) (k: Fin G.size → ℕ) (f: Tuple G k → ℂ) :
    tupleNorm G k (fun X => star (f X)) = tupleNorm G k f := by
  simp only [tupleNorm, norm_star]
theorem cell_transpose_operator_norm (G: PrimeGroups) (k: Fin G.size → ℕ) (Q: ℕ)
    (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ χ ∈ primitiveCharacters Q, ∀ ψ ∈ primitiveCharacters Q, χ ≠ ψ →
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ)
    (f : Tuple G k → ℂ) :
    tupleNorm G k (cellTransposeApply G k Q h ξ f) ≤
      (1 + (Q : ℝ) ^ 2 * δ / ξ) * tupleNorm G k f := by
  rw [cellTransposeApply_eq, tupleNorm_star]
  simpa only [tupleNorm_star] using cell_operator_norm G k Q h ξ δ hξ hδ hgram (fun X => star (f X))
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
open Filter
namespace Erdos821.S34Core
noncomputable section
open Blueprint Blueprint.Analytic
theorem gram_factor_le_two (L q ξexp K: ℝ) (Q: ℕ)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hKL : K ≤ L ^ (2 : ℕ))
    (hQ : (Q : ℝ) ≤ L ^ q) :
    1 + (Q : ℝ) ^ 2 * (K * L ^ (-(2 * q + ξexp + 2))) / L ^ (-ξexp) ≤ 2 := by
  have hLpos : 0 < L := by linarith
  have hξpos : 0 < L ^ (-ξexp) := Real.rpow_pos_of_pos hLpos _
  have hδ : 0 ≤ K * L ^ (-(2 * q + ξexp + 2)) := mul_nonneg hK (Real.rpow_nonneg hLpos.le _)
  have hQsq : (Q : ℝ) ^ 2 ≤ L ^ (2 * q) := by
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    have he : (L ^ q) ^ (2 : ℕ) = L ^ (2 * q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      norm_num
      ring
    rwa [he] at hs
  have hb : (Q : ℝ) ^ 2 * (K * L ^ (-(2 * q + ξexp + 2))) ≤ L ^ (-ξexp) := by
    calc
      _ ≤ L ^ (2 * q) * (K * L ^ (-(2 * q + ξexp + 2))) :=
        mul_le_mul_of_nonneg_right hQsq hδ
      _ = K * L ^ (-ξexp - 2) := by
        rw [mul_left_comm, ← Real.rpow_add hLpos]
        congr 1
        ring_nf
      _ = L ^ (-ξexp) * (K / L ^ (2 : ℕ)) := by
        rw [show -ξexp - 2 = -ξexp + (-2) by ring, Real.rpow_add hLpos,
          Real.rpow_neg hLpos.le (2 : ℝ), Real.rpow_two]
        ring
      _ ≤ L ^ (-ξexp) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one₀ (by positivity : (0 : ℝ) < L ^ (2 : ℕ))).mpr hKL) hξpos.le
      _ = _ := mul_one _
  have hd := (div_le_one₀ hξpos).mpr hb
  linarith
theorem eventually_cell_operator_norm (hchar: CharacterCellTask) (hc: HarmonicCharacters)
    (P : Geometry) (m : ℕ) (qexp ξexp : ℝ) (hq : 0 < qexp) (hξexp : 0 < ξexp) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ k, bigSlots G k m → ∀ (Q : ℕ) (h : ℝ), (Q : ℝ) ≤ L x ^ qexp → 0 < h →
      ∀ f : Tuple G k → ℂ,
        tupleNorm G k (cellApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f ∧
        tupleNorm G k (cellTransposeApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f := by
  let D := 2 * qexp + ξexp + 2
  have hD : 0 < D := by dsimp [D]; linarith
  obtain ⟨K, hK, hcell⟩ := hchar hc P m qexp D hq hD
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hcell, hL.eventually_ge_atTop (max 1 K)] with x hx hLx
  have hL1 : 1 ≤ L x := (le_max_left 1 K).trans hLx
  have hLpos : 0 < L x := by linarith
  have hKL : K ≤ L x ^ (2 : ℕ) := by
    have hkL := (le_max_right 1 K).trans hLx
    nlinarith
  intro G hG k hk Q h hQ hh f
  let δ := K * L x ^ (-D)
  have hδ : 0 ≤ δ := mul_nonneg hK.le (Real.rpow_nonneg hLpos.le _)
  have hξ : 0 < L x ^ (-ξexp) := Real.rpow_pos_of_pos hLpos _
  have hgram (j : ℤ) (_hj : L x ^ (-ξexp) ≤ cellMass G k h j)
      (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q)
      (ψ : CharacterIndex Q) (hψ : ψ ∈ primitiveCharacters Q) (hne : χ ≠ ψ) :
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ :=
    hx G hG k hk Q h j χ ψ hQ hh hχ hψ hne
  have hfac := gram_factor_le_two (L x) qexp ξexp K Q hL1 hK.le hKL hQ
  have hnorm := mul_le_mul_of_nonneg_right hfac
    (Real.sqrt_nonneg (∑ z, tupleWeight G k z * ‖f z‖ ^ 2))
  constructor
  · exact (cell_operator_norm G k Q h (L x ^ (-ξexp)) δ hξ hδ hgram f).trans hnorm
  · exact (cell_transpose_operator_norm G k Q h (L x ^ (-ξexp)) δ hξ hδ hgram f).trans hnorm
end
end Erdos821.S34Core
end

section
open Filter
namespace Erdos821.S34Core
theorem characterCellTask_proof: CharacterCellTask :=
  Erdos821.P4Cell.CharacterCellTask_proof
open Blueprint.Analytic
theorem cell_operator_norm_eventual (P: Geometry) (m: ℕ) (qexp ξexp: ℝ)
    (hq : 0 < qexp) (hξexp : 0 < ξexp) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ k, bigSlots G k m → ∀ (Q : ℕ) (h : ℝ), (Q : ℝ) ≤ L x ^ qexp → 0 < h →
      ∀ f : Tuple G k → ℂ,
        tupleNorm G k (cellApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f ∧
        tupleNorm G k (cellTransposeApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f :=
  eventually_cell_operator_norm characterCellTask_proof Erdos821.Blueprint.HarmonicCharacters_proof
    P m qexp ξexp hq hξexp
end Erdos821.S34Core
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
open scoped Classical in
def lineSet (Q: Finset ℕ): Finset (ℕ → ℕ) :=
  (Q.pi fun p => range (p + 1)).image fun f p => if h : p ∈ Q then f p h else 0
theorem lineAssignments_eq_lineSet (x: ℝ) (d: Data K) :
    lineAssignments x d = lineSet (bandPrimes x d) := rfl
theorem mem_lineSet {Q: Finset ℕ} {ℓ: ℕ → ℕ} :
    ℓ ∈ lineSet Q ↔ (∀ p ∈ Q, ℓ p ≤ p) ∧ ∀ p ∉ Q, ℓ p = 0 := by
  classical
  rw [lineSet, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun p hp => ?_, fun p hp => by simp [hp]⟩
    simpa [hp, Nat.lt_succ_iff] using mem_pi.1 hf p hp
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun p _ => ℓ p, mem_pi.2 fun p hp => mem_range.2 (Nat.lt_succ_of_le (h₁ p hp)), ?_⟩
    funext p
    by_cases hp : p ∈ Q <;> simp [hp, h₂]
theorem average_comp_eq {α β: Type*} [DecidableEq β] {s: Finset α} {t: Finset β} {f: α → β}
    (hf : ∀ x ∈ s, f x ∈ t) {N : ℕ} (hN : ∀ y ∈ t, #{x ∈ s | f x = y} = N) (hN0 : N ≠ 0)
    (F : β → ℂ) :
    ((#s : ℂ))⁻¹ * ∑ x ∈ s, F (f x) = ((#t : ℂ))⁻¹ * ∑ y ∈ t, F y := by
  have hs : #s = #t * N := by
    rw [card_eq_sum_card_fiberwise hf, sum_congr rfl hN, sum_const, smul_eq_mul]
  have hsum : ∑ x ∈ s, F (f x) = N * ∑ y ∈ t, F y := by
    rw [← sum_fiberwise_of_maps_to hf, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, hN y hy, nsmul_eq_mul]
  have hN0' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  rw [hs, hsum, Nat.cast_mul, mul_inv, mul_assoc, ← mul_assoc (N : ℂ)⁻¹, inv_mul_cancel₀ hN0',
    one_mul]
theorem isCoprime_row {R: Type*} [CommRing R] (g: Matrix.SpecialLinearGroup (Fin 2) R) :
    IsCoprime (g 0 0) (g 0 1) := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact ⟨g 1 1, -g 1 0, by linear_combination h⟩
theorem card_filter_row_eq {R: Type*} [CommRing R] [Fintype R] [DecidableEq R] {u c: R}
    (h : IsCoprime u c) :
    #{g : Matrix.SpecialLinearGroup (Fin 2) R | g 0 0 = u ∧ g 0 1 = c} = Fintype.card R := by
  obtain ⟨a, b, hab⟩ := h
  let i : R → Matrix.SpecialLinearGroup (Fin 2) R := fun t =>
    ⟨!![u, c; -b + t * u, a + t * c], by rw [Matrix.det_fin_two_of]; linear_combination hab⟩
  rw [← card_univ]
  refine (card_nbij' i (fun g => a * g 1 0 + b * g 1 1) (fun t _ => ?_) (fun g _ => mem_univ _)
    (fun t _ => ?_) (fun g hg => ?_)).symm
  · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl, rfl⟩)
  · simp only [i]
    simp
    linear_combination t * hab
  · obtain ⟨hu, hc⟩ := (mem_filter.1 hg).2
    have hdet := g.2
    rw [Matrix.det_fin_two, hu, hc] at hdet
    refine Subtype.ext ?_
    ext k l
    fin_cases k <;> fin_cases l
    · simp [i, hu]
    · simp [i, hc]
    · simp [i]
      linear_combination b * hdet + g 1 0 * hab
    · simp [i]
      linear_combination -a * hdet + g 1 1 * hab
def matLine {S: ℕ} (p: ℕ) (g: Matrix (Fin 2) (Fin 2) (ZMod S)): ℕ :=
  lineOf p (((g 0 1).val : ℤ), -((g 0 0).val : ℤ))
def localLine (p: ℕ) (z: ZMod p × ZMod p): ℕ :=
  if z.2 = 0 then p else (-z.1 * z.2⁻¹).val
theorem matLine_eq {S: ℕ} (p: ℕ) (g: Matrix (Fin 2) (Fin 2) (ZMod S)) :
    matLine p g = localLine p (((g 0 0).val : ZMod p), ((g 0 1).val : ZMod p)) := by
  simp only [matLine, lineOf, localLine, Int.cast_natCast, Int.cast_neg, neg_mul]
theorem localLine_le {p: ℕ} [NeZero p] (z: ZMod p × ZMod p): localLine p z ≤ p := by
  unfold localLine
  split_ifs
  · exact le_rfl
  · exact (ZMod.val_lt _).le
theorem card_localLine_eq {p: ℕ} [NeZero p] (hp: p.Prime) {l: ℕ} (hl: l ≤ p) :
    #{z : ZMod p × ZMod p | z ≠ 0 ∧ localLine p z = l} = p - 1 := by
  have := Fact.mk hp
  have hcard : #(univ.erase (0 : ZMod p)) = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [← hcard]
  rcases hl.lt_or_eq with hl | hl
  ·
    have hiff : ∀ z : ZMod p × ZMod p,
        z ≠ 0 ∧ localLine p z = l ↔ z.2 ≠ 0 ∧ z.1 = -(l : ZMod p) * z.2 := by
      intro z
      by_cases hz : z.2 = 0
      · simp only [localLine, hz, ↓reduceIte, hl.ne', and_false, ne_eq, not_true_eq_false,
          false_and]
      · have hz' : z ≠ 0 := fun h => hz (by rw [h]; rfl)
        simp only [localLine, hz, ↓reduceIte, ne_eq, hz', not_false_eq_true, true_and]
        have hval : ∀ w : ZMod p, w.val = l ↔ w = l := fun w =>
          ⟨fun h => by rw [← h, ZMod.natCast_zmod_val], fun h => by rw [h, ZMod.val_cast_of_lt hl]⟩
        rw [hval]
        have hu : IsUnit z.2 := isUnit_iff_ne_zero.2 hz
        constructor
        · intro h
          rw [← h]
          linear_combination -z.1 * ZMod.inv_mul_of_unit z.2 hu
        · intro h
          rw [h]
          linear_combination (l : ZMod p) * ZMod.mul_inv_of_unit z.2 hu
    refine card_nbij' Prod.snd (fun y => (-(l : ZMod p) * y, y)) (fun z hz => ?_)
      (fun y hy => ?_) (fun z hz => ?_) (fun y _ => rfl)
    · exact mem_coe.2 (mem_erase.2 ⟨((hiff z).1 (mem_filter.1 hz).2).1, mem_univ _⟩)
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hiff _).2 ⟨ne_of_mem_erase hy, rfl⟩⟩)
    · exact Prod.ext ((hiff z).1 (mem_filter.1 hz).2).2.symm rfl
  ·
    rw [hl]
    have hiff : ∀ z : ZMod p × ZMod p, z ≠ 0 ∧ localLine p z = p ↔ z.1 ≠ 0 ∧ z.2 = 0 := by
      intro z
      by_cases hz : z.2 = 0
      · simp only [localLine, hz, ↓reduceIte, and_true, ne_eq]
        exact not_congr ⟨fun h => by rw [h]; rfl, fun h => Prod.ext h hz⟩
      · simp only [localLine, hz, ↓reduceIte, (ZMod.val_lt _).ne, and_false]
    refine card_nbij' Prod.fst (fun x => (x, 0)) (fun z hz => ?_) (fun x hx => ?_)
      (fun z hz => ?_) (fun x _ => rfl)
    · exact mem_coe.2 (mem_erase.2 ⟨((hiff z).1 (mem_filter.1 hz).2).1, mem_univ _⟩)
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hiff _).2 ⟨ne_of_mem_erase hx, rfl⟩⟩)
    · exact Prod.ext rfl ((hiff z).1 (mem_filter.1 hz).2).2.symm
def reduce {P: Finset ℕ} {S: ℕ} (hS: ∏ p ∈ P, p = S): ZMod S →+* ∀ p: P, ZMod p :=
  RingHom.pi fun p => ZMod.castHom (by rw [← hS]; exact dvd_prod_of_mem (fun p => p) p.2) _
theorem reduce_apply {P: Finset ℕ} {S: ℕ} [NeZero S] (hS: ∏ p ∈ P, p = S) (x: ZMod S)
    (p : P) : reduce hS x p = (x.val : ZMod p) :=
  ZMod.cast_eq_val x
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
