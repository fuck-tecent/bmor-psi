import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeProjectivePackets
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticTuples
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.ScalarTraceMatrix
import Mathlib.Data.ZMod.QuotientRing

section

open scoped BigOperators
open Matrix OnePoint

namespace BlomerPascadiResearch

noncomputable def projectiveR {F : Type*} [Field F] [DecidableEq F] [Fintype F] (g : GL (Fin 2) F) :
    Matrix (OnePoint F) (OnePoint F) ℂ := by
  classical
  exact reducedPermutation (MulAction.toPermHom (GL (Fin 2) F) (OnePoint F) g)

theorem projectiveR_mul {F : Type*} [Field F] [DecidableEq F] [Fintype F] (g h : GL (Fin 2) F) :
    projectiveR g * projectiveR h = projectiveR (h * g) := by
  classical
  unfold projectiveR
  rw [map_mul, reduced_permutation_mul]

theorem projectiveR_adjoint {F : Type*} [Field F] [DecidableEq F] [Fintype F] (g : GL (Fin 2) F) :
    (projectiveR g).conjTranspose = projectiveR g⁻¹ := by
  classical
  unfold projectiveR
  rw [map_inv, reduced_permutation_adjoint]

theorem projectiveR_trace {F : Type*} [Field F] [DecidableEq F] [Fintype F] (g : GL (Fin 2) F) :
    (projectiveR g).trace = (projectiveReducedTrace g : ℂ) := by
  classical
  unfold projectiveR projectiveReducedTrace
  rw [reduced_permutation_trace]
  push_cast
  rfl

theorem projectiveR_apply {F : Type*} [Field F] [DecidableEq F] [Fintype F] (g : GL (Fin 2) F)
    (f : OnePoint F → ℂ) (hf : ∑ x, f x = 0) : projectiveR g *ᵥ f = fun x => f (g • x) := by
  classical
  exact reduced_permutation_apply _ f hf

theorem translation_add {F : Type*} [Field F] (h k : F) :
    primeTranslation h * primeTranslation k = primeTranslation (h + k) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [primeTranslation, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem translation_neg {F : Type*} [Field F] (h : F) : (primeTranslation h)⁻¹ = primeTranslation (-h) := by
  apply inv_eq_of_mul_eq_one_right
  rw [translation_add, add_neg_cancel]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [primeTranslation]

theorem inversion_inverse {F : Type*} [Field F] : (primeInversion F)⁻¹ = -(primeInversion F) := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [primeInversion]

theorem inversion_self_adjoint {F : Type*} [Field F] [DecidableEq F] [Fintype F] :
    (projectiveR (primeInversion F)).conjTranspose = projectiveR (primeInversion F) := by
  classical
  rw [projectiveR_adjoint, inversion_inverse]
  unfold projectiveR
  congr 1
  ext x
  exact OnePoint.neg_smul _ _

theorem translate_then_invert {F : Type*} [Field F] (h : F) :
    (primeTranslation h * primeInversion F).val = stepMatrix h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [primeTranslation, primeInversion, stepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def integerTranslation (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℤ) :
    Matrix (OnePoint F) (OnePoint F) ℂ := projectiveR (primeTranslation (k : F))

theorem integer_translation_add {F : Type*} [Field F] [Fintype F] [DecidableEq F] (i j : ℤ) :
    integerTranslation F i * integerTranslation F j = integerTranslation F (i + j) := by
  rw [integerTranslation, integerTranslation, integerTranslation, projectiveR_mul, translation_add,
    Int.cast_add, add_comm]

theorem integer_translation_adjoint {F : Type*} [Field F] [Fintype F] [DecidableEq F] (i : ℤ) :
    (integerTranslation F i).conjTranspose = integerTranslation F (-i) := by
  rw [integerTranslation, integerTranslation, projectiveR_adjoint, translation_neg, Int.cast_neg]

def fourProjectiveSteps {F : Type*} [Field F] (i j k r : ℤ) : GL (Fin 2) F :=
  (primeTranslation (i : F) * primeInversion F) * (primeTranslation (j : F) * primeInversion F) *
    (primeTranslation (k : F) * primeInversion F) * (primeTranslation (r : F) * primeInversion F)

theorem four_projective_steps_val {F : Type*} [Field F] (i j k r : ℤ) :
    (fourProjectiveSteps (F := F) i j k r).val =
      stepMatrix (i : F) * stepMatrix (j : F) * stepMatrix (k : F) * stepMatrix (r : F) := by
  unfold fourProjectiveSteps
  rw [Units.val_mul, Units.val_mul, Units.val_mul]
  rw [translate_then_invert, translate_then_invert, translate_then_invert, translate_then_invert]

theorem inversion_translation_word {F : Type*} [Field F] [Fintype F] [DecidableEq F] (i j k r : ℤ) :
    let M (h : ℤ) := projectiveR (primeInversion F) * integerTranslation F h
    (M r * M k * M j * M i).trace = (projectiveReducedTrace (fourProjectiveSteps (F := F) i j k r) : ℂ) := by
  dsimp only
  simp only [integerTranslation, projectiveR_mul, fourProjectiveSteps, projectiveR_trace, mul_assoc]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

/-- The matrix on a product of finite sets associated to one matrix on each factor. -/
noncomputable def productKernel {ι : Type*} [Fintype ι] {X : ι → Type*}
    (M : ∀ i, Matrix (X i) (X i) ℂ) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  fun x y => ∏ i, M i (x i) (y i)

theorem product_kernel_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (M N : ∀ i, Matrix (X i) (X i) ℂ) :
    productKernel M * productKernel N = productKernel (fun i => M i * N i) := by
  ext x z
  change (∑ y : ∀ i, X i, (∏ i, M i (x i) (y i)) * ∏ i, N i (y i) (z i)) =
    ∏ i, ∑ y : X i, M i (x i) y * N i y (z i)
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib ..).symm

theorem product_kernel_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (M : ∀ i, Matrix (X i) (X i) ℂ) : (productKernel M).trace = ∏ i, (M i).trace :=
  (Fintype.prod_sum (fun i x => M i x x)).symm

theorem product_kernel_adjoint {ι : Type*} [Fintype ι] {X : ι → Type*}
    (M : ∀ i, Matrix (X i) (X i) ℂ) :
    (productKernel M).conjTranspose = productKernel (fun i => (M i).conjTranspose) := by
  ext x y
  simp [productKernel, Matrix.conjTranspose_apply]

theorem product_kernel_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (M : ∀ i, Matrix (X i) (X i) ℂ) (f : ∀ i, X i → ℂ) :
    (productKernel M) *ᵥ (fun x => ∏ i, f i (x i)) = fun x => ∏ i, ((M i) *ᵥ (f i)) (x i) := by
  funext x
  change (∑ y : ∀ i, X i, (∏ i, M i (x i) (y i)) * ∏ i, f i (y i)) =
    ∏ i, ∑ y : X i, M i (x i) y * f i y
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib ..).symm

/-- Squarefree CRT, with target fields indexed by the actual prime divisors.
The construction also works at modulus one (empty tuple). -/
noncomputable def squarefreeCRT {q : ℕ} (hq : Squarefree q) :
    ZMod q ≃+* (∀ p : q.primeFactors, ZMod (p : ℕ)) :=
  (ZMod.ringEquivCongr (by
    change q = ∏ p : q.primeFactors, (p : ℕ)
    exact (Nat.prod_primeFactors_of_squarefree hq).symm.trans
      (Finset.prod_coe_sort q.primeFactors (fun p : ℕ => p)).symm)).trans
    (ZMod.prodEquivPi (fun p : q.primeFactors => (p : ℕ)) (fun i j hij =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
        (Nat.prime_of_mem_primeFactors j.property)).mpr (fun h => hij (Subtype.ext h))))

theorem squarefree_crt_intCast {q : ℕ} (hq : Squarefree q) (x : ℤ) (p : q.primeFactors) :
    squarefreeCRT hq (x : ZMod q) p = (x : ZMod (p : ℕ)) := by
  rw [map_intCast]; rfl

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

/-- Restrict a character on a direct product to one coordinate subgroup. -/
noncomputable def axisCharacter {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (χ : AddChar (∀ i, G i) ℂ) (i : ι) : AddChar (G i) ℂ where
  toFun x := χ (Pi.single i x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [Pi.single_add, AddChar.map_add_eq_mul]

theorem factor_product_character {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (χ : AddChar (∀ i, G i) ℂ) (x : ∀ i, G i) :
    χ x = ∏ i, axisCharacter χ i (x i) := by
  have hadd (s : Finset ι) :
      χ (∑ i ∈ s, Pi.single i (x i)) = ∏ i ∈ s, axisCharacter χ i (x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]; rfl
  have hx : (∑ i, Pi.single i (x i)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.single_eq_of_ne hij.symm _
    · simp
  exact (congrArg χ hx.symm).trans (hadd Finset.univ)

/-- A faithful character on a product is nontrivial in every nontrivial coordinate. -/
theorem axis_character_zero_mean {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (χ : AddChar (∀ i, G i) ℂ) (hχ : Function.Injective χ)
    (i : ι) [Fintype (G i)] [Nontrivial (G i)] : ∑ x, axisCharacter χ i x = 0 := by
  apply AddChar.sum_eq_zero_of_ne_one
  intro ht
  obtain ⟨x, hx⟩ := exists_ne (0 : G i)
  have hval : χ (Pi.single i x) = 1 := congrArg (fun ψ : AddChar (G i) ℂ => ψ x) ht
  have he : Pi.single i x = (0 : ∀ j, G j) := hχ (hval.trans χ.map_zero_eq_one.symm)
  have he' := congrFun he i
  exact hx (by simpa using he')

noncomputable def crtFrequency {q : ℕ} [NeZero q] (hq : Squarefree q) (m : ZMod q) :
    AddChar (∀ p : q.primeFactors, ZMod (p : ℕ)) ℂ :=
  (ZMod.stdAddChar.mulShift m).compAddMonoidHom (squarefreeCRT hq).symm.toAddMonoidHom

theorem crt_frequency_injective {q : ℕ} [NeZero q] (hq : Squarefree q) {m : ZMod q} (hm : IsUnit m) :
    Function.Injective (crtFrequency hq m) := by
  intro x y he
  exact (squarefreeCRT hq).symm.injective (hm.mul_left_cancel (ZMod.injective_stdAddChar he))

theorem factor_crt_frequency {q : ℕ} [NeZero q] (hq : Squarefree q) (m x : ZMod q) :
    ZMod.stdAddChar (m * x) = ∏ p, axisCharacter (crtFrequency hq m) p (squarefreeCRT hq x p) := by
  calc
    _ = crtFrequency hq m (squarefreeCRT hq x) := by
      change _ = ZMod.stdAddChar (m * (squarefreeCRT hq).symm (squarefreeCRT hq x))
      rw [RingEquiv.symm_apply_apply]
    _ = _ := factor_product_character (crtFrequency hq m) (squarefreeCRT hq x)

end BlomerPascadiResearch

end
