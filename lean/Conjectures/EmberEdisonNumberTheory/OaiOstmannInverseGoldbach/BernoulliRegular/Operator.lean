import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.BernoulliRegular.Trace

/-
Adapted from https://github.com/CBirkbeck/AINTLIB/blob/160e446617a2168c34c95bbe7a76c4105b392434/projects/FltRegularBernoulli/BernoulliRegular/GaussSum/SignInvariant/Operator.lean
Apache License 2.0.
-/

section

noncomputable section

namespace BernoulliRegular

open scoped BigOperators ComplexConjugate

section SignInvariant

variable (p : ℕ) [hp : Fact p.Prime]


noncomputable def normalizedDft : (ZMod p → ℂ) →ₗ[ℂ] (ZMod p → ℂ) :=
  ((Real.sqrt p : ℂ)⁻¹) •
    ((ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] (ZMod p → ℂ)).toLinearMap)


noncomputable def negArgumentLinearMap : (ZMod p → ℂ) →ₗ[ℂ] (ZMod p → ℂ) where
  toFun Φ x := Φ (-x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem normalizedDft_apply (Φ : ZMod p → ℂ) (x : ZMod p) :
    normalizedDft p Φ x = (Real.sqrt p : ℂ)⁻¹ * ZMod.dft Φ x := by
  simp [normalizedDft, smul_eq_mul]

theorem normalizedDft_sq_apply (Φ : ZMod p → ℂ) (x : ZMod p) :
    normalizedDft p (normalizedDft p Φ) x = Φ (-x) := by
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.2 (by exact_mod_cast hp.out.pos)
  have hscalar :
      (Real.sqrt p : ℂ)⁻¹ * ((Real.sqrt p : ℂ)⁻¹ * (p : ℂ)) = 1 := by
    field_simp [hsqrt_ne]
    have hsqrt_sq : ((Real.sqrt p : ℂ) ^ 2) = (p : ℂ) := by
      exact_mod_cast (Real.sq_sqrt hp_nonneg)
    simpa [pow_two] using hsqrt_sq.symm
  calc
    normalizedDft p (normalizedDft p Φ) x
        = ((Real.sqrt p : ℂ)⁻¹ * ((Real.sqrt p : ℂ)⁻¹ * (p : ℂ))) * Φ (-x) := by
            simp [normalizedDft, ZMod.dft_dft, mul_assoc, mul_left_comm, mul_comm]
    _ = Φ (-x) := by rw [hscalar, one_mul]


theorem normalizedDft_sq_eq_negArgument :
    (normalizedDft p).comp (normalizedDft p) = negArgumentLinearMap p := by
  apply LinearMap.ext
  intro Φ
  ext x
  exact normalizedDft_sq_apply (p := p) Φ x


def evenSubmodule : Submodule ℂ (ZMod p → ℂ) :=
  { carrier := {Φ | Function.Even Φ},
    zero_mem' := Function.Even.zero, add_mem' := fun hΦ hΨ => hΦ.add hΨ,
    smul_mem' := fun c _ hΦ => hΦ.const_smul c }


def oddSubmodule : Submodule ℂ (ZMod p → ℂ) :=
  { carrier := {Φ | Function.Odd Φ},
    zero_mem' := Function.Odd.zero, add_mem' := fun hΦ hΨ => hΦ.add hΨ,
    smul_mem' := fun c _ hΦ => hΦ.const_smul c }

theorem normalizedDft_maps_even {Φ : ZMod p → ℂ} (hΦ : Function.Even Φ) :
    Function.Even (normalizedDft p Φ) := by
  have hdft : Function.Even (ZMod.dft Φ) := (ZMod.dft_even_iff).2 hΦ
  simpa [normalizedDft] using hdft.const_smul ((Real.sqrt p : ℂ)⁻¹)

theorem normalizedDft_maps_odd {Φ : ZMod p → ℂ} (hΦ : Function.Odd Φ) :
    Function.Odd (normalizedDft p Φ) := by
  have hdft : Function.Odd (ZMod.dft Φ) := (ZMod.dft_odd_iff).2 hΦ
  simpa [normalizedDft] using hdft.const_smul ((Real.sqrt p : ℂ)⁻¹)


noncomputable def normalizedDftEven :
    evenSubmodule (p := p) →ₗ[ℂ] evenSubmodule (p := p) :=
  (normalizedDft (p := p)).restrict fun _ hΦ ↦ normalizedDft_maps_even (p := p) hΦ


noncomputable def normalizedDftOdd :
    oddSubmodule (p := p) →ₗ[ℂ] oddSubmodule (p := p) :=
  (normalizedDft (p := p)).restrict fun _ hΦ ↦ normalizedDft_maps_odd (p := p) hΦ


theorem normalizedDft_sq_eq_self_of_even {Φ : ZMod p → ℂ} (hΦ : Function.Even Φ) :
    normalizedDft p (normalizedDft p Φ) = Φ := by
  ext x
  rw [normalizedDft_sq_apply (p := p)]
  exact hΦ x


theorem normalizedDft_sq_eq_neg_self_of_odd {Φ : ZMod p → ℂ} (hΦ : Function.Odd Φ) :
    normalizedDft p (normalizedDft p Φ) = -Φ := by
  ext x
  rw [normalizedDft_sq_apply (p := p)]
  simpa [Pi.neg_apply] using hΦ x


theorem normalizedDftEven_sq :
    (normalizedDftEven (p := p)).comp (normalizedDftEven (p := p)) =
      (LinearMap.id : evenSubmodule (p := p) →ₗ[ℂ] evenSubmodule (p := p)) := by
  ext Φ x
  exact congrFun (normalizedDft_sq_eq_self_of_even (p := p) Φ.2) x


theorem normalizedDftOdd_sq :
    (normalizedDftOdd (p := p)).comp (normalizedDftOdd (p := p)) =
      -(LinearMap.id : oddSubmodule (p := p) →ₗ[ℂ] oddSubmodule (p := p)) := by
  ext Φ x
  exact congrFun (normalizedDft_sq_eq_neg_self_of_odd (p := p) Φ.2) x


noncomputable def fourierMatrix : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun x k ↦ ZMod.stdAddChar (N := p) (-(x * k))


noncomputable def normalizedFourierMatrix : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun x k ↦ (Real.sqrt p : ℂ)⁻¹ * ZMod.stdAddChar (N := p) (-(x * k))

theorem normalizedFourierMatrix_eq_smul_fourierMatrix :
    normalizedFourierMatrix p = ((Real.sqrt p : ℂ)⁻¹) • fourierMatrix p := by
  ext x k
  simp [normalizedFourierMatrix, fourierMatrix, smul_eq_mul]


theorem toMatrix_dft_eq_fourierMatrix :
    LinearMap.toMatrix (Pi.basisFun ℂ (ZMod p)) (Pi.basisFun ℂ (ZMod p))
        ((ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] (ZMod p → ℂ)).toLinearMap) =
      fourierMatrix p := by
  ext x k
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  simpa [fourierMatrix, mul_comm] using
    (dft_basisFun_apply (p := p) (x := k) (k := x))


theorem toMatrix_normalizedDft_eq_normalizedFourierMatrix :
    LinearMap.toMatrix (Pi.basisFun ℂ (ZMod p)) (Pi.basisFun ℂ (ZMod p))
        (normalizedDft p) =
      normalizedFourierMatrix p := by
  ext x k
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  rw [normalizedDft_apply]
  simpa [normalizedFourierMatrix, mul_comm] using
    congrArg (fun z : ℂ ↦ (Real.sqrt p : ℂ)⁻¹ * z)
      (dft_basisFun_apply (p := p) (x := k) (k := x))


theorem det_normalizedDft_eq_det_normalizedFourierMatrix :
    LinearMap.det (normalizedDft p) = Matrix.det (normalizedFourierMatrix p) := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (ZMod p)) (normalizedDft p),
    toMatrix_normalizedDft_eq_normalizedFourierMatrix]



noncomputable def zmodEquivFin : ZMod p ≃ Fin p :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  (ZMod.finEquiv p).symm.toEquiv

theorem zmodEquivFin_symm_apply (i : Fin p) :
    (zmodEquivFin (p := p)).symm i = (i : ZMod p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  change ZMod.finEquiv p i = (i : ZMod p)
  cases p with
  | zero =>
      exact (hp.out.ne_zero rfl).elim
  | succ n =>
      have hrefl : ZMod.finEquiv (n + 1) i = i := rfl
      rw [hrefl]
      exact (Fin.cast_val_eq_self i).symm


noncomputable def normalizedFourierMatrixFin : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.reindex (zmodEquivFin (p := p)) (zmodEquivFin (p := p)) (normalizedFourierMatrix p)


noncomputable def fourierMatrixFin : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.reindex (zmodEquivFin (p := p)) (zmodEquivFin (p := p)) (fourierMatrix p)

theorem normalizedFourierMatrixFin_eq_smul_fourierMatrixFin :
    normalizedFourierMatrixFin p = ((Real.sqrt p : ℂ)⁻¹) • fourierMatrixFin p := by
  ext i j
  simp [normalizedFourierMatrixFin, fourierMatrixFin, normalizedFourierMatrix_eq_smul_fourierMatrix]



theorem det_normalizedFourierMatrix_eq_det_normalizedFourierMatrixFin :
    Matrix.det (normalizedFourierMatrix p) = Matrix.det (normalizedFourierMatrixFin p) := by
  rw [normalizedFourierMatrixFin,
    Matrix.det_reindex_self (zmodEquivFin (p := p)) (normalizedFourierMatrix p)]

end SignInvariant

end BernoulliRegular
