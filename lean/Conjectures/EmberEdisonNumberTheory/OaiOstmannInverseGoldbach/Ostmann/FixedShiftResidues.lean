import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PermutedAdditiveCancellation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCount
import Mathlib.Analysis.Complex.Trigonometric
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootContradiction
import Mathlib.Algebra.Field.ZMod

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/TwoBadFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem two_bad_nonprincipal_le {p : ℕ} [Fact p.Prime]
    (F G : MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (ν : MulChar (ZMod p) ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hF : (∑ χ : MulChar (ZMod p) ℂ,
      ∑ α ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
        ∑ a : ZMod p, ‖F χ α a‖ ^ 4) ≤ T)
    (hG : (∑ ψ : MulChar (ZMod p) ℂ,
      ∑ β ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
        ∑ a : ZMod p, ‖G ψ β a‖ ^ 4) ≤ T) :
    (∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      if ν * ψ⁻¹ ≠ 1 ∧ ν⁻¹ * χ⁻¹ ≠ 1 then
        ‖F χ (ν * ψ⁻¹) a‖ ^ 2 * ‖G ψ (ν⁻¹ * χ⁻¹) (-a)‖ ^ 2 else 0) ≤ T := by
  have hFn : 0 ≤ ∑ χ : MulChar (ZMod p) ℂ,
      ∑ α ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
        ∑ a : ZMod p, ‖F χ α a‖ ^ 4 := by positivity
  have hGn : 0 ≤ ∑ ψ : MulChar (ZMod p) ℂ,
      ∑ β ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
        ∑ a : ZMod p, ‖G ψ β a‖ ^ 4 := by positivity
  have h := (two_bad_twist_cauchy F G ν).trans (mul_le_mul hF hG hGn hT)
  nlinarith

theorem two_bad_fourier_sum_le {p : ℕ} [Fact p.Prime]
    (F G : MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (ν : MulChar (ZMod p) ℂ) (T K M R S : ℝ)
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hF4 : (∑ χ : MulChar (ZMod p) ℂ,
      ∑ α ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
        ∑ a : ZMod p, ‖F χ α a‖ ^ 4) ≤ T)
    (hG4 : (∑ ψ : MulChar (ZMod p) ℂ,
      ∑ β ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
        ∑ a : ZMod p, ‖G ψ β a‖ ^ 4) ≤ T)
    (hFn : ∀ χ α, α ≠ 1 → ∀ a, ‖F χ α a‖ ^ 2 ≤ K)
    (hGn : ∀ ψ β, β ≠ 1 → ∀ a, ‖G ψ β a‖ ^ 2 ≤ K)
    (hFp : ∀ χ a, ‖F χ 1 a‖ ^ 2 ≤ M)
    (hFsum : (∑ χ : MulChar (ZMod p) ℂ, ∑ a : ZMod p, ‖F χ 1 a‖ ^ 2) ≤ S)
    (hGsum : (∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p, ‖G ψ 1 a‖ ^ 2) ≤ S)
    (hGenergy : ∀ ψ, (∑ a : ZMod p, ‖G ψ 1 a‖ ^ 2) ≤ R) :
    (∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      ‖F χ (ν * ψ⁻¹) a‖ ^ 2 * ‖G ψ (ν⁻¹ * χ⁻¹) (-a)‖ ^ 2) ≤
      T + 2 * K * S + M * R := by
  classical
  let n := ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
    if ν * ψ⁻¹ ≠ 1 ∧ ν⁻¹ * χ⁻¹ ≠ 1 then
      ‖F χ (ν * ψ⁻¹) a‖ ^ 2 * ‖G ψ (ν⁻¹ * χ⁻¹) (-a)‖ ^ 2 else 0
  have hn : n ≤ T := two_bad_nonprincipal_le F G ν T hT hF4 hG4
  have hneg (ψ : MulChar (ZMod p) ℂ) :
      (∑ a : ZMod p, ‖G ψ 1 (-a)‖ ^ 2) = ∑ a : ZMod p, ‖G ψ 1 a‖ ^ 2 :=
    (Equiv.neg (ZMod p)).bijective.sum_comp (fun a => ‖G ψ 1 a‖ ^ 2)
  have hp (χ ψ : MulChar (ZMod p) ℂ) (a : ZMod p) :
      ‖F χ (ν * ψ⁻¹) a‖ ^ 2 * ‖G ψ (ν⁻¹ * χ⁻¹) (-a)‖ ^ 2 ≤
        (if ν * ψ⁻¹ ≠ 1 ∧ ν⁻¹ * χ⁻¹ ≠ 1 then
          ‖F χ (ν * ψ⁻¹) a‖ ^ 2 * ‖G ψ (ν⁻¹ * χ⁻¹) (-a)‖ ^ 2 else 0) +
        (if ψ = ν then K * ‖F χ 1 a‖ ^ 2 else 0) +
        (if χ = ν⁻¹ then K * ‖G ψ 1 (-a)‖ ^ 2 else 0) +
        (if χ = ν⁻¹ ∧ ψ = ν then M * ‖G ψ 1 (-a)‖ ^ 2 else 0) := by
    by_cases hα : ν * ψ⁻¹ = 1 <;> by_cases hβ : ν⁻¹ * χ⁻¹ = 1
    · have hψ : ψ = ν := (mul_inv_eq_one.mp hα).symm
      have hχ : χ = ν⁻¹ := (mul_inv_eq_one.mp hβ).symm
      simp [hχ, hψ]
      have h := mul_le_mul_of_nonneg_right (hFp ν⁻¹ a) (sq_nonneg ‖G ν 1 (-a)‖)
      have h₁ := mul_nonneg hK (sq_nonneg ‖F ν⁻¹ 1 a‖)
      have h₂ := mul_nonneg hK (sq_nonneg ‖G ν 1 (-a)‖)
      linarith
    · have hψ : ψ = ν := (mul_inv_eq_one.mp hα).symm
      have hχ : χ ≠ ν⁻¹ := by intro h; apply hβ; simp [h]
      simpa [hψ, hχ, hβ, mul_comm] using
        mul_le_mul_of_nonneg_right (hGn ν _ hβ (-a)) (sq_nonneg ‖F χ 1 a‖)
    · have hψ : ψ ≠ ν := by intro h; apply hα; simp [h]
      have hχ : χ = ν⁻¹ := (mul_inv_eq_one.mp hβ).symm
      simpa [hχ, hψ, hα] using
        mul_le_mul_of_nonneg_right (hFn ν⁻¹ _ hα a) (sq_nonneg ‖G ψ 1 (-a)‖)
    · have hψ : ψ ≠ ν := by intro h; apply hα; simp [h]
      have hχ : χ ≠ ν⁻¹ := by intro h; apply hβ; simp [h]
      simp [hα, hβ, hψ, hχ]
  calc
    _ ≤ n + K * (∑ χ : MulChar (ZMod p) ℂ, ∑ a : ZMod p, ‖F χ 1 a‖ ^ 2) +
        K * (∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p, ‖G ψ 1 a‖ ^ 2) +
        M * (∑ a : ZMod p, ‖G ν 1 a‖ ^ 2) := by
      calc
        _ ≤ ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
            ((if ν * ψ⁻¹ ≠ 1 ∧ ν⁻¹ * χ⁻¹ ≠ 1 then
              ‖F χ (ν * ψ⁻¹) a‖ ^ 2 * ‖G ψ (ν⁻¹ * χ⁻¹) (-a)‖ ^ 2 else 0) +
            (if ψ = ν then K * ‖F χ 1 a‖ ^ 2 else 0) +
            (if χ = ν⁻¹ then K * ‖G ψ 1 (-a)‖ ^ 2 else 0) +
            (if χ = ν⁻¹ ∧ ψ = ν then M * ‖G ψ 1 (-a)‖ ^ 2 else 0)) :=
          Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ =>
            Finset.sum_le_sum fun a _ => hp χ ψ a
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel,
            Finset.sum_const_zero, n]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          simp only [← Finset.mul_sum, hneg]
          simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ ≤ T + K * S + K * S + M * R := by
      exact add_le_add (add_le_add (add_le_add hn
        (mul_le_mul_of_nonneg_left hFsum hK))
        (mul_le_mul_of_nonneg_left hGsum hK))
        (mul_le_mul_of_nonneg_left (hGenergy ν) hM)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/HermitianNormBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem hermitian_norm_bound {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (B : ℝ) (hB : 0 ≤ B) (heig : ∀ i, |hA.eigenvalues i| ≤ B) : ‖A‖ ≤ B := by
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  simpa only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs] using heig i

 theorem matrix_quadratic_norm_bound (A : Matrix ι ι ℂ) (B : ℝ)
    (hB : ‖A‖ ≤ B) (u : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ B * ∑ i, ‖u i‖ ^ 2 := by
  let v : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm u
  let w : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (A *ᵥ u)
  have hinner : inner ℂ v w = star u ⬝ᵥ (A *ᵥ u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  have hv : ‖v‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  have hw : ‖w‖ ≤ B * ‖v‖ := (Matrix.l2_opNorm_mulVec A v).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  rw [← hinner]
  calc
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (B * ‖v‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg v)
    _ = B * ∑ i, ‖u i‖ ^ 2 := by rw [← hv]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/CosecantHilbertBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def cosecantMatrix (x : ι → ℝ) : Matrix ι ι ℂ :=
  imaginaryKernelMatrix (fun s t => cosecantKernel (x s) (x t))

omit [Fintype ι] [DecidableEq ι] in
 theorem cosecantMatrix_hermitian (x : ι → ℝ) : (cosecantMatrix x).IsHermitian :=
  imaginaryKernelMatrix_hermitian _ (fun _ _ => cosecantKernel_skew _ _)

 theorem cosecant_eigenvalue_bound (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (μ : ℝ) (u : ι → ℂ)
    (hu : 0 < ∑ s, ‖u s‖ ^ 2) (heig : cosecantMatrix x *ᵥ u = (μ : ℂ) • u) :
    μ ^ 2 ≤ 1 / δ ^ 2 := by
  exact kernel_eigenvalue_bound
    (fun s t => cosecantKernel (x s) (x t))
    (fun s t => cotangentKernel (x s) (x t))
    (fun _ => cosecantKernel_self _) (fun _ => cotangentKernel_self _)
    (fun _ _ => cosecantKernel_skew _ _) (fun _ _ => cotangentKernel_skew _ _)
    (fun r s t hrs hrt hst => cosecantKernel_triple _ _ _
      (circleSeparated_sine_ne_zero x δ hδ hx hrs)
      (circleSeparated_sine_ne_zero x δ hδ hx hrt)
      (circleSeparated_sine_ne_zero x δ hδ hx hst))
    (1 / δ ^ 2) μ (cosecant_row_sum_bound x δ hδ hx) u hu heig

 theorem cosecantMatrix_norm_bound (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) : ‖cosecantMatrix x‖ ≤ 1 / δ := by
  apply hermitian_norm_bound (cosecantMatrix_hermitian x) (1 / δ) (by positivity)
  intro i
  let hA := cosecantMatrix_hermitian x
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hu : 0 < ∑ s, ‖(hA.eigenvectorBasis i) s‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, hnorm]
    norm_num
  have hb := cosecant_eigenvalue_bound x δ hδ hx (hA.eigenvalues i)
    (hA.eigenvectorBasis i) hu (hA.mulVec_eigenvectorBasis i)
  have hinv : 0 < 1 / δ := by positivity
  have heq : 1 / δ ^ 2 = (1 / δ) ^ 2 := by ring
  rw [heq] at hb
  nlinarith [sq_abs (hA.eigenvalues i), abs_nonneg (hA.eigenvalues i)]

 theorem cosecant_hilbert_bound (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (u : ι → ℂ) :
    ‖∑ s, ∑ t, star (u s) * (cosecantKernel (x s) (x t) : ℂ) * u t‖ ≤
      (1 / δ) * ∑ s, ‖u s‖ ^ 2 := by
  have hb := matrix_quadratic_norm_bound (cosecantMatrix x) (1 / δ)
    (cosecantMatrix_norm_bound x δ hδ hx) u
  have he : star u ⬝ᵥ (cosecantMatrix x *ᵥ u) =
      Complex.I * (∑ s, ∑ t, star (u s) * (cosecantKernel (x s) (x t) : ℂ) * u t) := by
    simp only [dotProduct, mulVec, Pi.star_apply, cosecantMatrix, imaginaryKernelMatrix,
      Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [he, norm_mul, Complex.norm_I, one_mul] at hb
  exact hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SieveGeometricKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def sieveHalfPhase (t : ℝ) : ℂ :=
  Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)

@[simp] theorem sieveHalfPhase_zero : sieveHalfPhase 0 = 1 := by simp [sieveHalfPhase]

 theorem sieveHalfPhase_add (s t : ℝ) :
    sieveHalfPhase (s + t) = sieveHalfPhase s * sieveHalfPhase t := by
  simp only [sieveHalfPhase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem sieveHalfPhase_norm (t : ℝ) : ‖sieveHalfPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

 theorem sieveHalfPhase_sine (t : ℝ) :
    (2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ) =
      sieveHalfPhase t - sieveHalfPhase (-t) := by
  unfold sieveHalfPhase
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

 theorem sieveHalfPhase_two_step (s t : ℝ) :
    ((2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ)) * sieveHalfPhase s =
      sieveHalfPhase (s + t) - sieveHalfPhase (s - t) := by
  rw [sieveHalfPhase_sine, sieveHalfPhase_add, sub_eq_add_neg s t, sieveHalfPhase_add]
  ring

 theorem sieve_geometric_kernel_mul (M : ℕ) (J t : ℝ) :
    ((2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ)) *
      (∑ n ∈ Finset.range M, sieveHalfPhase (2 * (J + (n : ℝ)) * t)) =
        sieveHalfPhase ((2 * (J + M) - 1) * t) - sieveHalfPhase ((2 * J - 1) * t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hs := sieveHalfPhase_two_step (2 * (J + M) * t) t
    rw [show 2 * (J + (M : ℝ)) * t + t = (2 * (J + (M + 1 : ℕ)) - 1) * t by
      push_cast; ring,
      show 2 * (J + (M : ℝ)) * t - t = (2 * (J + M) - 1) * t by ring] at hs
    rw [hs]
    ring

 theorem sieve_geometric_kernel (M : ℕ) (J t : ℝ)
    (ht : Real.sin (Real.pi * t) ≠ 0) :
    (∑ n ∈ Finset.range M, sieveHalfPhase (2 * (J + (n : ℝ)) * t)) =
      ((sieveHalfPhase ((2 * (J + M) - 1) * t) - sieveHalfPhase ((2 * J - 1) * t)) /
        ((2 : ℂ) * Complex.I)) * (Real.sin (Real.pi * t) : ℂ)⁻¹ := by
  have hs := sieve_geometric_kernel_mul M J t
  have htC : (Real.sin (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast ht
  have hfactor : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  apply (mul_left_cancel₀ (mul_ne_zero hfactor htC))
  rw [hs, div_eq_mul_inv]
  symm
  calc
    _ = (((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I)⁻¹) *
        ((Real.sin (Real.pi * t) : ℂ) * (Real.sin (Real.pi * t) : ℂ)⁻¹) *
          (sieveHalfPhase ((2 * (J + M) - 1) * t) - sieveHalfPhase ((2 * J - 1) * t)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hfactor, mul_inv_cancel₀ htC]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SievePhaseGram.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem sieveHalfPhase_star (t : ℝ) : star (sieveHalfPhase t) = sieveHalfPhase (-t) := by
  unfold sieveHalfPhase
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

 theorem sieveHalfPhase_difference (s t : ℝ) :
    sieveHalfPhase s * star (sieveHalfPhase t) = sieveHalfPhase (s - t) := by
  rw [sieveHalfPhase_star, ← sieveHalfPhase_add, sub_eq_add_neg]

 theorem finite_complex_norm_expansion {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ((‖∑ s, f s‖ ^ 2 : ℝ) : ℂ) = ∑ s, ∑ t, f s * star (f t) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [← Complex.star_def, star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

 theorem sieve_phase_gram {ι : Type*} [Fintype ι] (x : ι → ℝ) (b : ι → ℂ)
    (M : ℕ) (J : ℝ) :
    ((∑ n ∈ Finset.range M, ‖∑ s, b s * sieveHalfPhase (2 * (J + (n : ℝ)) * x s)‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ∑ t, b s * star (b t) *
        ∑ n ∈ Finset.range M, sieveHalfPhase (2 * (J + (n : ℝ)) * (x s - x t)) := by
  simp only [Complex.ofReal_sum, finite_complex_norm_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [star_mul]
  rw [show 2 * (J + (n : ℝ)) * (x s - x t) =
    2 * (J + (n : ℝ)) * x s - 2 * (J + (n : ℝ)) * x t by ring,
    ← sieveHalfPhase_difference]
  ring

 theorem twisted_cosecant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ)
    (b : ι → ℂ) (L : ℝ) :
    ‖∑ s, ∑ t, b s * star (b t) * sieveHalfPhase (L * (x s - x t)) *
      (cosecantKernel (x s) (x t) : ℂ)‖ ≤ (1 / δ) * ∑ s, ‖b s‖ ^ 2 := by
  let u := fun s => star (b s * sieveHalfPhase (L * x s))
  have he : (∑ s, ∑ t, b s * star (b t) * sieveHalfPhase (L * (x s - x t)) *
      (cosecantKernel (x s) (x t) : ℂ)) =
      ∑ s, ∑ t, star (u s) * (cosecantKernel (x s) (x t) : ℂ) * u t := by
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    simp only [u, star_star, star_mul]
    rw [show L * (x s - x t) = L * x s - L * x t by ring,
      ← sieveHalfPhase_difference]
    ring
  rw [he]
  have hb := cosecant_hilbert_bound x δ hδ hx u
  simpa only [u, norm_star, norm_mul, sieveHalfPhase_norm, mul_one] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SieveDualEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def twistedCosecantSum (x : ι → ℝ) (b : ι → ℂ) (L : ℝ) : ℂ :=
  ∑ s, ∑ t, b s * star (b t) * sieveHalfPhase (L * (x s - x t)) *
    (cosecantKernel (x s) (x t) : ℂ)

omit [Fintype ι] in
 theorem sieve_pair_kernel (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ)
    (M : ℕ) (J : ℝ) (s t : ι) :
    (∑ n ∈ Finset.range M, sieveHalfPhase (2 * (J + (n : ℝ)) * (x s - x t))) =
      (if s = t then (M : ℂ) else 0) +
        ((sieveHalfPhase ((2 * (J + M) - 1) * (x s - x t)) -
          sieveHalfPhase ((2 * J - 1) * (x s - x t))) / ((2 : ℂ) * Complex.I)) *
          (cosecantKernel (x s) (x t) : ℂ) := by
  by_cases hst : s = t
  · subst t
    simp
  · rw [ite_eq_right hst, zero_add]
    simpa only [cosecantKernel, Complex.ofReal_inv] using
      sieve_geometric_kernel M J (x s - x t) (circleSeparated_sine_ne_zero x δ hδ hx hst)

 theorem sieve_dual_energy_identity (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (b : ι → ℂ) (M : ℕ) (J : ℝ) :
    ((∑ n ∈ Finset.range M, ‖∑ s, b s * sieveHalfPhase (2 * (J + (n : ℝ)) * x s)‖ ^ 2 : ℝ) : ℂ) =
      ((M : ℝ) * ∑ s, ‖b s‖ ^ 2 : ℝ) +
        ((2 : ℂ) * Complex.I)⁻¹ *
          (twistedCosecantSum x b (2 * (J + M) - 1) - twistedCosecantSum x b (2 * J - 1)) := by
  rw [sieve_phase_gram]
  simp_rw [sieve_pair_kernel x δ hδ hx M J]
  have he (s t : ι) : b s * star (b t) *
      ((if s = t then (M : ℂ) else 0) +
        ((sieveHalfPhase ((2 * (J + M) - 1) * (x s - x t)) -
          sieveHalfPhase ((2 * J - 1) * (x s - x t))) / ((2 : ℂ) * Complex.I)) *
          (cosecantKernel (x s) (x t) : ℂ)) =
      (if s = t then (M : ℂ) * ((‖b s‖ ^ 2 : ℝ) : ℂ) else 0) +
        ((2 : ℂ) * Complex.I)⁻¹ *
          (b s * star (b t) * sieveHalfPhase ((2 * (J + M) - 1) * (x s - x t)) *
              (cosecantKernel (x s) (x t) : ℂ) -
            b s * star (b t) * sieveHalfPhase ((2 * J - 1) * (x s - x t)) *
              (cosecantKernel (x s) (x t) : ℂ)) := by
    by_cases hst : s = t
    · subst t
      simp only [↓reduceIte, sub_self, mul_zero, sieveHalfPhase_zero,
        cosecantKernel_self, Complex.ofReal_zero, mul_one, add_zero]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      ring
    · simp only [hst, ↓reduceIte, zero_add, div_eq_mul_inv]
      ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_mul, twistedCosecantSum]

 theorem sieve_dual_energy_bound (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (b : ι → ℂ) (M : ℕ) (J : ℝ) :
    (∑ n ∈ Finset.range M, ‖∑ s, b s * sieveHalfPhase (2 * (J + (n : ℝ)) * x s)‖ ^ 2) ≤
      ((M : ℝ) + 1 / δ) * ∑ s, ‖b s‖ ^ 2 := by
  have hi := sieve_dual_energy_identity x δ hδ hx b M J
  have htop := twisted_cosecant_bound x δ hδ hx b (2 * (J + M) - 1)
  have hbottom := twisted_cosecant_bound x δ hδ hx b (2 * J - 1)
  change ‖twistedCosecantSum x b (2 * (J + M) - 1)‖ ≤ _ at htop
  change ‖twistedCosecantSum x b (2 * J - 1)‖ ≤ _ at hbottom
  have htri := norm_add_le (((M : ℝ) * ∑ s, ‖b s‖ ^ 2 : ℝ) : ℂ)
    (((2 : ℂ) * Complex.I)⁻¹ *
      (twistedCosecantSum x b (2 * (J + M) - 1) - twistedCosecantSum x b (2 * J - 1)))
  have hdiff := norm_sub_le (twistedCosecantSum x b (2 * (J + M) - 1))
    (twistedCosecantSum x b (2 * J - 1))
  rw [← hi] at htri
  have hE : 0 ≤ ∑ s, ‖b s‖ ^ 2 := Finset.sum_nonneg (fun s _ => sq_nonneg _)
  have hN : 0 ≤ ∑ n ∈ Finset.range M,
      ‖∑ s, b s * sieveHalfPhase (2 * (J + (n : ℝ)) * x s)‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) hE),
    norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I] at htri
  norm_num at htri
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SeparatedAdditiveSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators

noncomputable def sievePhaseMatrix {ι : Type*} (x : ι → ℝ) (M : ℕ) (J : ℝ) :
    Matrix ι (Fin M) ℂ :=
  Matrix.of (fun s n => sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s))

 theorem sievePhaseMatrix_adjoint {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (M : ℕ) (J : ℝ) (b : ι → ℂ) (n : Fin M) :
    ((sievePhaseMatrix x M J)ᴴ *ᵥ b) n =
      star (∑ s, star (b s) * sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s)) := by
  simp only [mulVec, dotProduct, conjTranspose_apply, sievePhaseMatrix, Matrix.of_apply,
    star_sum, star_mul, star_star]

 theorem separated_additive_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ)
    (M : ℕ) (J : ℝ) (c : Fin M → ℂ) :
    (∑ s, ‖∑ n, c n * sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s)‖ ^ 2) ≤
      ((M : ℝ) + 1 / δ) * ∑ n, ‖c n‖ ^ 2 := by
  have hdual (b : ι → ℂ) :
      (∑ n, ‖((sievePhaseMatrix x M J)ᴴ *ᵥ b) n‖ ^ 2) ≤
        ((M : ℝ) + 1 / δ) * ∑ s, ‖b s‖ ^ 2 := by
    simp only [sievePhaseMatrix_adjoint, norm_star]
    have hb := sieve_dual_energy_bound x δ hδ hx (fun s => star (b s)) M J
    rw [← Fin.sum_univ_eq_sum_range] at hb
    simpa only [norm_star] using hb
  have hK : 0 ≤ (M : ℝ) + 1 / δ := by positivity
  have h := finite_matrix_duality (sievePhaseMatrix x M J) ((M : ℝ) + 1 / δ) hK hdual c
  simpa only [mulVec, dotProduct, sievePhaseMatrix, Matrix.of_apply, mul_comm] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/HarmonicTestTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem uniform_fiber_test_error (B S : Finset ℕ) (r : ℕ → ℕ) (f : ℕ → ℝ)
    (hr : ∀ a ∈ B, r a ∈ S) :
    residueTestError S (fiberMass B (fun _ => 1 / (B.card : ℝ)) r) f =
      residueTestMean B (fun a => f (r a)) - residueTestMean S f := by
  rw [residueTestError, sum_fiberMass_mul B S _ r f hr]
  simp only [residueTestMean, one_div, ← Finset.mul_sum]
  ring


theorem harmonic_collision_test_errors (P R : Finset ℕ) (hPR : P ⊆ R)
    (S T : ℕ → Finset ℕ) (μ ν f : ℕ → ℕ → ℝ) (B E : ℝ) (hB : 0 < B)
    (hprime : ∀ p ∈ R, p.Prime)
    (hS : ∀ p ∈ R, (S p).Nonempty) (hT : ∀ p ∈ R, (T p).Nonempty)
    (hcard : ∀ p ∈ R, (S p).card + (T p).card ≤ p)
    (hf : ∀ p ∈ P, ∀ r ∈ S p, |f p r| ≤ 1)
    (hlog : ∀ p ∈ P, B ≤ Real.log (p : ℝ))
    (hbudget : (∑ p ∈ R, Real.log (p : ℝ) *
      collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ E) :
    (∑ p ∈ P, (p : ℝ)⁻¹ * residueTestError (S p) (μ p) (f p) ^ 2) ≤ E / B := by
  apply (le_div_iff₀ hB).mpr
  rw [mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpR := hPR hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hpR).pos
      have hh := collisionDefect_controls_tests p (S p) (T p) (μ p) (ν p) (f p)
        (fun _ => 0) (hS p hpR) (hT p hpR) (hcard p hpR) (hf p hp)
        (by intros; norm_num)
      have hz : residueTestError (T p) (ν p) (fun _ => 0) = 0 := by
        simp [residueTestError, residueTestMean]
      rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at hh
      have herr : (p : ℝ)⁻¹ * residueTestError (S p) (μ p) (f p) ^ 2 ≤
          collisionDefect p (S p) (T p) (μ p) (ν p) := by
        apply (le_of_mul_le_mul_left _ hp0)
        calc
          _ = residueTestError (S p) (μ p) (f p) ^ 2 := by field_simp
          _ ≤ _ := hh
      calc
        _ ≤ Real.log (p : ℝ) * ((p : ℝ)⁻¹ * residueTestError (S p) (μ p) (f p) ^ 2) :=
          mul_le_mul_of_nonneg_right (hlog p hp) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left herr (hB.le.trans (hlog p hp))
    _ ≤ ∑ p ∈ R, Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hPR
      intro p hp _
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (hprime p hp).one_le))
        (collisionDefect_nonneg _ _ _ _ (hS p hp) (hT p hp) (hcard p hp))
    _ ≤ E := hbudget

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/ReducedFractionSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 theorem reduced_fraction_cross_injective (q r h k : ℕ) (hq : 0 < q)
    (_hr : 0 < r) (hc : h.Coprime q) (kc : k.Coprime r) (he : h * r = k * q) :
    q = r ∧ h = k := by
  have hqr : q ∣ r := hc.symm.dvd_mul_left.mp (by rw [he]; exact dvd_mul_left q k)
  have hrq : r ∣ q := kc.symm.dvd_mul_left.mp (by rw [← he]; exact dvd_mul_left r h)
  have hqeq : q = r := Nat.dvd_antisymm hqr hrq
  refine ⟨hqeq, ?_⟩
  subst r
  exact Nat.eq_of_mul_eq_mul_right hq (by simpa only [mul_comm] using he)

 theorem reduced_fraction_circle_separation (Q q r h k : ℕ)
    (hq : 0 < q) (hr : 0 < r) (hqQ : q ≤ Q) (hrQ : r ≤ Q)
    (hh : h < q) (hk : k < r) (hc : h.Coprime q) (kc : k.Coprime r)
    (hne : (q, h) ≠ (r, k)) (m : ℤ) :
    1 / (Q : ℝ) ^ 2 ≤ |(h : ℝ) / q - (k : ℝ) / r - m| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hQR : (0 : ℝ) < Q := lt_of_lt_of_le hqR (by exact_mod_cast hqQ)
  let t : ℝ := (h : ℝ) / q - (k : ℝ) / r - m
  have ht : t ≠ 0 := by
    intro ht0
    have hhlo : 0 ≤ (h : ℝ) / q := by positivity
    have hklo : 0 ≤ (k : ℝ) / r := by positivity
    have hhhi : (h : ℝ) / q < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hh)
    have hkhi : (k : ℝ) / r < 1 := (div_lt_one hrR).mpr (by exact_mod_cast hk)
    have hmlo : (-1 : ℝ) < m := by dsimp [t] at ht0; linarith
    have hmhi : (m : ℝ) < 1 := by dsimp [t] at ht0; linarith
    have hm : m = 0 := by
      have hlo : (-1 : ℤ) < m := by exact_mod_cast hmlo
      have hhi : m < (1 : ℤ) := by exact_mod_cast hmhi
      omega
    have heR : (h : ℝ) * r = (k : ℝ) * q := by
      dsimp [t] at ht0
      rw [hm, Int.cast_zero, sub_zero, sub_eq_zero] at ht0
      exact (div_eq_div_iff hqR.ne' hrR.ne').mp ht0
    have heN : h * r = k * q := by exact_mod_cast heR
    obtain ⟨hqr, hhk⟩ := reduced_fraction_cross_injective q r h k hq hr hc kc heN
    exact hne (Prod.ext hqr hhk)
  let N : ℤ := (h : ℤ) * r - (k : ℤ) * q - m * q * r
  have hN : (N : ℝ) = (q : ℝ) * r * t := by
    dsimp [N, t]
    push_cast
    field_simp
  have hN0 : N ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero] at hN
    exact ht ((mul_eq_zero.mp hN.symm).resolve_left (mul_ne_zero hqR.ne' hrR.ne'))
  have hN1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN0
  have hN1R : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast hN1
  rw [hN, abs_mul, abs_mul, abs_of_pos hqR, abs_of_pos hrR] at hN1R
  have hprod : (q : ℝ) * r ≤ (Q : ℝ) ^ 2 := by
    have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hrQ' : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
    nlinarith
  have hhprod := mul_le_mul_of_nonneg_right hprod (abs_nonneg t)
  change 1 / (Q : ℝ) ^ 2 ≤ |t|
  apply (div_le_iff₀ (sq_pos_of_pos hQR)).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/AdditiveSieveProof.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

abbrev ReducedFractionIndex (Q : ℕ) :=
  Σ q : {q : ℕ // q ∈ Finset.Icc 1 Q}, {h : ℕ // h ∈ reducedNumerators q.val}

noncomputable def reducedFractionPoint (Q : ℕ) (s : ReducedFractionIndex Q) : ℝ :=
  (s.2.val : ℝ) / s.1.val

 theorem reducedFractionPoint_separated (Q : ℕ) :
    CircleSeparated (reducedFractionPoint Q) (1 / (Q : ℝ) ^ 2) := by
  intro s t hst m
  rcases s with ⟨⟨q, hq⟩, ⟨h, hh⟩⟩
  rcases t with ⟨⟨r, hr⟩, ⟨k, hk⟩⟩
  simp only [Finset.mem_Icc] at hq hr
  simp only [reducedNumerators, Finset.mem_filter, Finset.mem_range] at hh hk
  have hne : (q, h) ≠ (r, k) := by
    intro he
    have hqr := congrArg Prod.fst he
    have hhk := congrArg Prod.snd he
    dsimp at hqr hhk
    subst r
    subst k
    exact hst rfl
  exact reduced_fraction_circle_separation Q q r h k (by omega) (by omega)
    hq.2 hr.2 hh.1 hk.1 hh.2 hk.2 hne m

 theorem sieveAdditivePhase_eq_half (q h : ℕ) (J : ℤ) (n : ℕ) :
    sieveAdditivePhase q h (J + (n : ℤ)) =
      sieveHalfPhase (2 * ((J : ℝ) + (n : ℝ)) * ((h : ℝ) / q)) := by
  unfold sieveAdditivePhase sieveHalfPhase
  congr 1
  push_cast
  ring

 theorem reducedFraction_sum (Q : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ s : ReducedFractionIndex Q, f s.1.val s.2.val) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ reducedNumerators q, f q h := by
  rw [Fintype.sum_sigma]
  change (∑ q : Finset.Icc 1 Q, ∑ h : reducedNumerators q.val, f q.val h.val) = _
  simp_rw [Finset.sum_coe_sort]
  exact Finset.sum_coe_sort (Finset.Icc 1 Q)
    (fun q : ℕ => ∑ h ∈ reducedNumerators q, f q h)

 theorem publishedAdditiveLargeSieve : PublishedAdditiveLargeSieve := by
  classical
  intro M Q _hM hQ J c
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hδ : 0 < 1 / (Q : ℝ) ^ 2 := by positivity
  have h := separated_additive_sieve (reducedFractionPoint Q) (1 / (Q : ℝ) ^ 2)
    hδ (reducedFractionPoint_separated Q) M (J : ℝ) c
  have hconst : 1 / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by field_simp
  rw [hconst] at h
  change (∑ s : ReducedFractionIndex Q,
    ‖∑ n, c n * sieveHalfPhase (2 * ((J : ℝ) + (n.val : ℝ)) *
      ((s.2.val : ℝ) / s.1.val))‖ ^ 2) ≤ _ at h
  rw [reducedFraction_sum Q (fun q h =>
    ‖∑ n, c n * sieveHalfPhase (2 * ((J : ℝ) + (n.val : ℝ)) *
      ((h : ℝ) / q))‖ ^ 2)] at h
  simpa only [additiveSieveSum, sieveAdditivePhase_eq_half] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SieveWeightMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem sieve_weight_mass (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ U ∈ P.powerset, ∏ p ∈ U, w p) = ∏ p ∈ P, (1 + w p) :=
  (Finset.prod_one_add P).symm

 theorem sieve_weight_moment (P : Finset ℕ) (w L : ℕ → ℝ)
    (hw : ∀ p ∈ P, 1 + w p ≠ 0) :
    (∑ U ∈ P.powerset, (∏ p ∈ U, w p) * ∑ p ∈ U, L p) =
      (∏ p ∈ P, (1 + w p)) * ∑ p ∈ P, (w p / (1 + w p)) * L p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hfresh (U : Finset ℕ) (hU : U ∈ P.powerset) : p ∉ U :=
      fun h => hp (Finset.mem_powerset.mp hU h)
    have hwP : ∀ q ∈ P, 1 + w q ≠ 0 := fun q hq => hw q (Finset.mem_insert_of_mem hq)
    have hwp : 1 + w p ≠ 0 := hw p (Finset.mem_insert_self _ _)
    have hsecond :
        (∑ U ∈ P.powerset, (∏ q ∈ insert p U, w q) * ∑ q ∈ insert p U, L q) =
          w p * (L p * (∏ q ∈ P, (1 + w q)) +
            ∑ U ∈ P.powerset, (∏ q ∈ U, w q) * ∑ q ∈ U, L q) := by
      calc
        _ = ∑ U ∈ P.powerset,
            w p * (L p * (∏ q ∈ U, w q) + (∏ q ∈ U, w q) * ∑ q ∈ U, L q) := by
          apply Finset.sum_congr rfl
          intro U hU
          rw [Finset.prod_insert (hfresh U hU), Finset.sum_insert (hfresh U hU)]
          ring
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sieve_weight_mass]
    rw [Finset.sum_powerset_insert hp, hsecond, ih hwP, Finset.prod_insert hp,
      Finset.sum_insert hp]
    field_simp [hwp]
    ring

 theorem fixed_shift_weight_moment (P : Finset ℕ) (j : ℝ)
    (hj : 0 ≤ j) (hP : ∀ p ∈ P, j < (p : ℝ)) :
    (∑ U ∈ P.powerset, (∏ p ∈ U, j / ((p : ℝ) - j)) * ∑ p ∈ U, Real.log (p : ℝ)) =
      (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - j)) *
        (j * ∑ p ∈ P, Real.log (p : ℝ) / p) := by
  have hfactor (p : ℕ) (hp : p ∈ P) : 1 + j / ((p : ℝ) - j) = (p : ℝ) / ((p : ℝ) - j) := by
    have hn : (p : ℝ) - j ≠ 0 := ne_of_gt (sub_pos.mpr (hP p hp))
    field_simp [hn]
    ring
  have hprob (p : ℕ) (hp : p ∈ P) :
      (j / ((p : ℝ) - j)) / (1 + j / ((p : ℝ) - j)) = j / p := by
    rw [hfactor p hp]
    have hn : (p : ℝ) - j ≠ 0 := ne_of_gt (sub_pos.mpr (hP p hp))
    have hnp : (p : ℝ) ≠ 0 := ne_of_gt (lt_of_le_of_lt hj (hP p hp))
    field_simp
  rw [sieve_weight_moment P _ _ (fun p hp => by
    rw [hfactor p hp]
    exact (div_pos (lt_of_le_of_lt hj (hP p hp)) (sub_pos.mpr (hP p hp))).ne')]
  rw [Finset.prod_congr rfl hfactor]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hprob p hp]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SieveWeightTruncation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem finite_weight_truncation {ι : Type*} (S : Finset ι) (w cost : ι → ℝ)
    (L : ℝ) (hL : 0 < L) (hw : ∀ s ∈ S, 0 ≤ w s) (hc : ∀ s ∈ S, 0 ≤ cost s)
    (hmean : (∑ s ∈ S, w s * cost s) ≤ (L / 2) * ∑ s ∈ S, w s) :
    (∑ s ∈ S, w s) / 2 ≤ ∑ s ∈ S.filter (fun s => cost s ≤ L), w s := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun s => cost s ≤ L) w
  have hbad : L * (∑ s ∈ S.filter (fun s => ¬ cost s ≤ L), w s) ≤
      ∑ s ∈ S, w s * cost s := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ s ∈ S.filter (fun s => ¬ cost s ≤ L), w s * cost s := by
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hlt : L < cost s := lt_of_not_ge hs'.2
        nlinarith [hw s hs'.1]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun s hs _ => mul_nonneg (hw s hs) (hc s hs))
  nlinarith

 theorem fixed_shift_short_weight (P : Finset ℕ) (j Q : ℝ)
    (hj : 0 ≤ j) (hQ : 1 < Q) (hP : ∀ p ∈ P, j < (p : ℝ))
    (hmean : j * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ Real.log Q / 2) :
    ((∏ p ∈ P, (p : ℝ) / ((p : ℝ) - j)) / 2) ≤
      ∑ U ∈ P.powerset.filter (fun U : Finset ℕ => (∑ p ∈ U, Real.log (p : ℝ)) ≤ Real.log Q),
        ∏ p ∈ U, j / ((p : ℝ) - j) := by
  have hfactor (p : ℕ) (hp : p ∈ P) :
      1 + j / ((p : ℝ) - j) = (p : ℝ) / ((p : ℝ) - j) := by
    have hn : (p : ℝ) - j ≠ 0 := ne_of_gt (sub_pos.mpr (hP p hp))
    field_simp [hn]
    ring
  have hmass : (∑ U ∈ P.powerset, ∏ p ∈ U, j / ((p : ℝ) - j)) =
      ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - j) := by
    rw [sieve_weight_mass]
    exact Finset.prod_congr rfl hfactor
  have hweight (U : Finset ℕ) (hU : U ∈ P.powerset) :
      0 ≤ ∏ p ∈ U, j / ((p : ℝ) - j) := by
    exact Finset.prod_nonneg (fun p hp => div_nonneg hj
      (sub_pos.mpr (hP p (Finset.mem_powerset.mp hU hp))).le)
  have hcost (U : Finset ℕ) (hU : U ∈ P.powerset) :
      0 ≤ ∑ p ∈ U, Real.log (p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    have hp' : (0 : ℝ) < p := lt_of_le_of_lt hj (hP p (Finset.mem_powerset.mp hU hp))
    have hpN : 1 ≤ p := by
      have hpNat : 0 < p := by exact_mod_cast hp'
      omega
    exact Real.log_nonneg (by exact_mod_cast hpN)
  have hmass0 : 0 ≤ ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - j) :=
    Finset.prod_nonneg (fun p hp => div_nonneg (Nat.cast_nonneg p) (sub_pos.mpr (hP p hp)).le)
  have hm : (∑ U ∈ P.powerset,
      (∏ p ∈ U, j / ((p : ℝ) - j)) * ∑ p ∈ U, Real.log (p : ℝ)) ≤
      (Real.log Q / 2) * ∑ U ∈ P.powerset, ∏ p ∈ U, j / ((p : ℝ) - j) := by
    rw [fixed_shift_weight_moment P j hj hP, hmass]
    nlinarith [mul_le_mul_of_nonneg_left hmean hmass0]
  have h := finite_weight_truncation P.powerset
    (fun U => ∏ p ∈ U, j / ((p : ℝ) - j)) (fun U => ∑ p ∈ U, Real.log (p : ℝ))
    (Real.log Q) (Real.log_pos hQ) hweight hcost hm
  rwa [hmass] at h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/BoundedSieveSubsets.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def boundedSieveSubsets (P : Finset ℕ) (Q : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun U : Finset ℕ => (∏ p ∈ U, p) ≤ Q

 theorem sieve_subset_log_iff (U : Finset ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hU : ∀ p ∈ U, 0 < p) :
    (∑ p ∈ U, Real.log (p : ℝ)) ≤ Real.log (Q : ℝ) ↔ (∏ p ∈ U, p) ≤ Q := by
  have hprod : (0 : ℝ) < (∏ p ∈ U, p : ℕ) := by
    exact_mod_cast Finset.prod_pos hU
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have heq : (∑ p ∈ U, Real.log (p : ℝ)) = Real.log ((∏ p ∈ U, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    exact fun p hp => Nat.cast_ne_zero.mpr (hU p hp).ne'
  rw [heq, Real.log_le_log_iff hprod hQR]
  exact_mod_cast Iff.rfl

 theorem fixed_shift_bounded_weight (P : Finset ℕ) (j : ℝ) (Q : ℕ)
    (hj : 0 ≤ j) (hQ : 2 ≤ Q) (hP : ∀ p ∈ P, j < (p : ℝ))
    (hmean : j * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ Real.log (Q : ℝ) / 2) :
    ((∏ p ∈ P, (p : ℝ) / ((p : ℝ) - j)) / 2) ≤
      ∑ U ∈ boundedSieveSubsets P Q, ∏ p ∈ U, j / ((p : ℝ) - j) := by
  have hQpos : 0 < Q := by omega
  have hpos : ∀ p ∈ P, 0 < p := by
    intro p hp
    exact_mod_cast lt_of_le_of_lt hj (hP p hp)
  have hsets : P.powerset.filter (fun U : Finset ℕ =>
      (∑ p ∈ U, Real.log (p : ℝ)) ≤ Real.log (Q : ℝ)) = boundedSieveSubsets P Q := by
    ext U
    simp only [boundedSieveSubsets, Finset.mem_filter]
    apply and_congr_right
    intro hU
    exact sieve_subset_log_iff U Q hQpos (fun p hp => hpos p (Finset.mem_powerset.mp hU hp))
  have h := fixed_shift_short_weight P j Q hj (by exact_mod_cast hQ) hP hmean
  rwa [hsets] at h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/OccupiedResidueCollision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def occupiedResidues (A : Set ℕ) (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun r => ∃ a ∈ A, a % p = r

 theorem mem_occupiedResidues {A : Set ℕ} {p r : ℕ} :
    r ∈ occupiedResidues A p ↔ r < p ∧ ∃ a ∈ A, a % p = r := by
  classical
  simp only [occupiedResidues, Finset.mem_filter, Finset.mem_range]

 theorem occupiedResidues_nonempty {A : Set ℕ} (hA : A.Nonempty) {p : ℕ}
    (hp : 0 < p) : (occupiedResidues A p).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨a % p, mem_occupiedResidues.mpr ⟨Nat.mod_lt a hp, a, ha, rfl⟩⟩

 theorem uniformResidueCollision_support_lower (A : Set ℕ) (s : Finset ℕ)
    (hs : s.Nonempty) (hsA : ∀ a ∈ s, a ∈ A) {p : ℕ} (hp : 0 < p) :
    1 / ((occupiedResidues A p).card : ℝ) ≤ uniformResidueCollision s p := by
  classical
  have hA : A.Nonempty := by obtain ⟨a, ha⟩ := hs; exact ⟨a, hsA a ha⟩
  have hmap : ∀ a ∈ s, a % p ∈ occupiedResidues A p := by
    intro a ha
    exact mem_occupiedResidues.mpr ⟨Nat.mod_lt a hp, a, hsA a ha, rfl⟩
  have hmass : (∑ r ∈ occupiedResidues A p,
      fiberMass s (fun _ => 1 / (s.card : ℝ)) (fun a => a % p) r) = 1 := by
    rw [sum_fiberMass s (occupiedResidues A p) _ _ hmap]
    exact sum_uniform_mass s hs
  have h := inverse_card_le_collision (occupiedResidues A p) _
    (occupiedResidues_nonempty hA hp) hmass
  rw [fiberMass_sq_eq_residueMass_sq s (occupiedResidues A p) _ _ hp hmap
    (fun _ _ _ _ => Iff.rfl)] at h
  exact h

 theorem occupiedResidues_reciprocal_bound (A : Set ℕ) (s P : Finset ℕ)
    (hs : s.Nonempty) (hsA : ∀ a ∈ s, a ∈ A) (Y : ℕ) (hY : 1 ≤ Y)
    (hbound : ∀ a ∈ s, a ≤ Y) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, Real.log (p : ℝ) / ((occupiedResidues A p).card : ℝ)) ≤
      Real.log (Y : ℝ) + (1 / (s.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) := by
  have hdiam : ∀ a ∈ s, ∀ b ∈ s, Nat.dist a b ≤ Y := by
    intro a ha b hb
    rcases le_total a b with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab]
      exact (Nat.sub_le b a).trans (hbound b hb)
    · rw [Nat.dist_eq_sub_of_le_right hba]
      exact (Nat.sub_le a b).trans (hbound a ha)
  have hupper := uniformResidueCollision_upper P s hs Y hY hP hdiam
  apply le_trans _ hupper
  apply Finset.sum_le_sum
  intro p hp
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (uniformResidueCollision_support_lower A s hs hsA (hP p hp).pos)
    (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le))

 theorem summandPrefix_occupied_bound (A : Set ℕ) (P : Finset ℕ) (Y : ℕ)
    (hY : 1 ≤ Y) (hs : (summandPrefix A Y).Nonempty) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, Real.log (p : ℝ) / ((occupiedResidues A p).card : ℝ)) ≤
      Real.log (Y : ℝ) + (1 / ((summandPrefix A Y).card : ℝ)) *
        ∑ p ∈ P, Real.log (p : ℝ) :=
  occupiedResidues_reciprocal_bound A (summandPrefix A Y) P hs
    (fun a ha => (mem_summandPrefix A Y a).mp ha |>.1) Y hY
    (fun a ha => (mem_summandPrefix A Y a).mp ha |>.2) hP

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FullSummandResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def negativeOccupiedResidues (B : Set ℕ) (p : ℕ) : Finset (ZMod p) :=
  (occupiedResidues B p).image fun r : ℕ => -(r : ZMod p)

noncomputable def allowedSummandResidues (B : Set ℕ) (p : ℕ) [NeZero p] :
    Finset (ZMod p) := Finset.univ \ negativeOccupiedResidues B p

 theorem mem_negativeOccupiedResidues (B : Set ℕ) (p : ℕ) (hp : 0 < p) (r : ZMod p) :
    r ∈ negativeOccupiedResidues B p ↔ ∃ b ∈ B, -(b : ZMod p) = r := by
  unfold negativeOccupiedResidues
  constructor
  · intro hr
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hr
    obtain ⟨_, b, hb, hbs⟩ := mem_occupiedResidues.mp hs
    refine ⟨b, hb, ?_⟩
    rw [← hbs, ZMod.natCast_mod] at he
    exact he
  · rintro ⟨b, hb, rfl⟩
    refine Finset.mem_image.mpr ⟨b % p, ?_, ?_⟩
    · exact mem_occupiedResidues.mpr ⟨Nat.mod_lt b hp, b, hb, rfl⟩
    · rw [ZMod.natCast_mod]

 theorem negativeOccupiedResidues_card (B : Set ℕ) (p : ℕ) :
    (negativeOccupiedResidues B p).card = (occupiedResidues B p).card := by
  unfold negativeOccupiedResidues
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  have he := (ZMod.natCast_eq_natCast_iff' a b p).mp (neg_injective hab)
  rw [Nat.mod_eq_of_lt (mem_occupiedResidues.mp ha).1,
    Nat.mod_eq_of_lt (mem_occupiedResidues.mp hb).1] at he
  exact he

 theorem allowedSummandResidues_card (B : Set ℕ) (p : ℕ) [NeZero p] :
    (allowedSummandResidues B p).card + (occupiedResidues B p).card = p := by
  rw [← negativeOccupiedResidues_card B p]
  change (Finset.univ \ negativeOccupiedResidues B p).card +
    (negativeOccupiedResidues B p).card = p
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, ZMod.card]

 theorem EventuallyPrimeSumset.full_residue_avoidance {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) :
    ∃ N, ∀ p, p.Prime → ∀ a ∈ A, N + p < a →
      (a : ZMod p) ∉ negativeOccupiedResidues B p := by
  obtain ⟨N, hN⟩ := h.prime_not_dvd_large_sum
  refine ⟨N, ?_⟩
  intro p hp a ha hlarge hr
  obtain ⟨b, hb, he⟩ := (mem_negativeOccupiedResidues B p hp.pos _).mp hr
  apply hN p hp a ha b hb (by omega) (by omega)
  apply (ZMod.natCast_eq_zero_iff (a + b) p).mp
  rw [Nat.cast_add, ← he]
  simp

 theorem occupied_to_allowed_ratio (B : Set ℕ) (p : ℕ) [NeZero p]
    (hS : (allowedSummandResidues B p).Nonempty) :
    ((occupiedResidues B p).card : ℝ) / p ≤
      (p : ℝ) / (allowedSummandResidues B p).card - 1 := by
  have hcard := allowedSummandResidues_card B p
  have hcardR : ((allowedSummandResidues B p).card : ℝ) +
      (occupiedResidues B p).card = p := by exact_mod_cast hcard
  have hSpos : (0 : ℝ) < (allowedSummandResidues B p).card := by
    exact_mod_cast hS.card_pos
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hν : (0 : ℝ) ≤ (occupiedResidues B p).card := Nat.cast_nonneg _
  calc
    _ ≤ ((occupiedResidues B p).card : ℝ) / (allowedSummandResidues B p).card :=
      div_le_div_of_nonneg_left hν hSpos (by linarith)
    _ = _ := by
      field_simp
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def finiteShiftAllowed (B : Finset ℕ) (p : ℕ) : Finset (ZMod p) :=
  ((Finset.range p).image fun r : ℕ => (r : ZMod p)) \
    (B.image fun b : ℕ => -(b : ZMod p))

 theorem zmod_range_image (p : ℕ) [NeZero p] :
    ((Finset.range p).image fun r : ℕ => (r : ZMod p)) = Finset.univ := by
  ext x
  constructor
  · intro _
    exact Finset.mem_univ x
  · intro _
    exact Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

 theorem finiteShiftAllowed_card (B : Finset ℕ) (p : ℕ) [NeZero p]
    (hB : ∀ b ∈ B, b < p) : (finiteShiftAllowed B p).card + B.card = p := by
  have hinj : Set.InjOn (fun b : ℕ => -(b : ZMod p)) B := by
    intro a ha b hb he
    have hmod := (ZMod.natCast_eq_natCast_iff' a b p).mp (neg_injective he)
    simpa only [Nat.mod_eq_of_lt (hB a ha), Nat.mod_eq_of_lt (hB b hb)] using hmod
  rw [finiteShiftAllowed, zmod_range_image, ← Finset.card_image_of_injOn hinj,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, ZMod.card]

 theorem finiteShiftAllowed_mem_of_prime (B : Finset ℕ) (p a : ℕ) [NeZero p]
    (hp : p.Prime) (ha : p < a) (hprime : ∀ b ∈ B, (a + b).Prime) :
    (a : ZMod p) ∈ finiteShiftAllowed B p := by
  rw [finiteShiftAllowed, zmod_range_image]
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hmem
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hmem
  have hdvd : p ∣ a + b := by
    apply (ZMod.natCast_eq_zero_iff (a + b) p).mp
    rw [Nat.cast_add, ← he]
    simp
  have heq := ((hprime b hb).dvd_iff_eq hp.one_lt.ne').mp hdvd
  omega

end Ostmann

end OAI

end
