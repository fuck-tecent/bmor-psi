import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightExtension
import Mathlib.NumberTheory.Height.Projectivization

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Absolute
section

namespace NumberField

open Function IntermediateField Module

section Def

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]

private lemma numberField_adjoin_range {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    NumberField (adjoin ℚ (Set.range x)) :=
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
    finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
  {}

open scoped Classical in

noncomputable def absMulHeight (x : ι → K) : ℝ :=
  if hx : ∀ i, IsIntegral ℚ (x i) then
    haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
      finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
    haveI : NumberField (adjoin ℚ (Set.range x)) := {}
    Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
      ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹
  else 1

noncomputable def absLogHeight (x : ι → K) : ℝ := Real.log (absMulHeight x)

lemma absLogHeight_eq_log_absMulHeight (x : ι → K) :
    absLogHeight x = Real.log (absMulHeight x) :=
  rfl

private lemma absMulHeight_def {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i))
    [NumberField (adjoin ℚ (Set.range x))] :
    absMulHeight x =
      Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹ := by
  rw [absMulHeight, dite_eq_left_of_eq_true (eq_true hx)]

open scoped Classical in

lemma absMulHeight_eq_one_of_not_isIntegral {x : ι → K} (hx : ¬ ∀ i, IsIntegral ℚ (x i)) :
    absMulHeight x = 1 := by
  rw [absMulHeight, dite_eq_right_of_eq_false (eq_false hx)]

lemma absLogHeight_eq_zero_of_not_isIntegral {x : ι → K} (hx : ¬ ∀ i, IsIntegral ℚ (x i)) :
    absLogHeight x = 0 := by
  rw [absLogHeight, absMulHeight_eq_one_of_not_isIntegral hx, Real.log_one]

end Def

section RingEquiv

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] {ι : Type*} [Finite ι]

theorem mulHeight_comp_ringEquiv (e : K ≃+* L) (x : ι → K) :
    Height.mulHeight (e ∘ x) = Height.mulHeight x := by
  let : Algebra K L := e.toRingHom.toAlgebra
  have hb : Function.Bijective (Algebra.linearMap K L) := e.bijective
  have h1 : finrank K L = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap K L) hb).finrank_eq, finrank_self]
  simpa [h1, RingHom.algebraMap_toAlgebra] using (mulHeight_pow_finrank (K := K) (L := L) x).symm

end RingEquiv

section FieldOfDefinition

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]

private lemma rpow_inv_natCast_mul {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (a ^ n) ^ (((m * n : ℕ) : ℝ))⁻¹ = a ^ ((m : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp

theorem absMulHeight_eq_of_mem {E : IntermediateField ℚ K} [NumberField E] {x : ι → K}
    (hx : ∀ i, x i ∈ E) :
    absMulHeight x = Height.mulHeight (fun i ↦ (⟨x i, hx i⟩ : E)) ^ ((finrank ℚ E : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦
    (Algebra.IsIntegral.isIntegral (⟨x i, hx i⟩ : E)).map E.val
  have hFE : adjoin ℚ (Set.range x) ≤ E := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  have := numberField_adjoin_range hint
  let : Algebra (adjoin ℚ (Set.range x)) E := (inclusion hFE).toAlgebra
  have : IsScalarTower ℚ (adjoin ℚ (Set.range x)) E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((inclusion hFE).commutes r).symm
  have : Module.Finite (adjoin ℚ (Set.range x)) E :=
    Module.Finite.of_restrictScalars_finite ℚ _ E
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) E) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
      = fun i ↦ (⟨x i, hx i⟩ : E) := rfl
  rw [absMulHeight_def hint, ← hcomp, ← mulHeight_pow_finrank,
    ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) E,
    rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := E)).ne']

end FieldOfDefinition

section NumberFieldBase

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

theorem absMulHeight_eq (x : ι → K) :
    absMulHeight x = Height.mulHeight x ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦ Algebra.IsIntegral.isIntegral _
  have := numberField_adjoin_range hint
  have : Module.Finite (adjoin ℚ (Set.range x)) K :=
    Module.Finite.of_restrictScalars_finite ℚ _ K
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) K) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = x := rfl
  rw [absMulHeight_def hint]
  conv_rhs => rw [← hcomp]
  rw [← mulHeight_pow_finrank, ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) K,
    rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := K)).ne']

theorem absLogHeight_eq (x : ι → K) :
    absLogHeight x = ((finrank ℚ K : ℝ))⁻¹ * Height.logHeight x := by
  rw [absLogHeight, absMulHeight_eq, Real.log_rpow (Height.mulHeight_pos x),
    Height.logHeight_eq_log_mulHeight]

end NumberFieldBase

section Comp

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {ι : Type*} [Finite ι]

theorem absMulHeight_comp (f : K →ₐ[ℚ] L) (x : ι → K) :
    absMulHeight (f ∘ x) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hfx : ∀ i, IsIntegral ℚ ((f ∘ x) i) := fun i ↦ (hx i).map f
    have := numberField_adjoin_range hx
    have := numberField_adjoin_range hfx
    have hmap : (adjoin ℚ (Set.range x)).map f = adjoin ℚ (Set.range (f ∘ x)) := by
      rw [adjoin_map, Set.range_comp]
    let e : adjoin ℚ (Set.range x) ≃ₐ[ℚ] adjoin ℚ (Set.range (f ∘ x)) :=
      ((adjoin ℚ (Set.range x)).equivMap f).trans (equivOfEq hmap)
    have hcomp : (e.toRingEquiv : _ → _) ∘
        (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        = fun i ↦ (⟨(f ∘ x) i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range (f ∘ x))) := by
      funext i
      exact Subtype.ext rfl
    rw [absMulHeight_def hfx, absMulHeight_def hx, ← hcomp, mulHeight_comp_ringEquiv,
      e.toLinearEquiv.finrank_eq]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral]
    intro h
    exact hx fun i ↦
      ((isAlgebraic_algHom_iff f f.injective).mp (h i).isAlgebraic).isIntegral

theorem absLogHeight_comp (f : K →ₐ[ℚ] L) (x : ι → K) :
    absLogHeight (f ∘ x) = absLogHeight x :=
  congrArg Real.log (absMulHeight_comp f x)

end Comp

section ArakelovComp

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
variable {κ : Type*} [Fintype κ]

theorem arakelovMulHeight_rpow_comp (f : F →+* L) (x : κ → F) :
    arakelovMulHeight (f ∘ x) ^ ((finrank ℚ L : ℝ))⁻¹
      = arakelovMulHeight x ^ ((finrank ℚ F : ℝ))⁻¹ := by
  let : Algebra F L := f.toAlgebra
  have : IsScalarTower ℚ F L :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hmul : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have hkey : arakelovMulHeight x ^ finrank F L = arakelovMulHeight (f ∘ x) := by
    simpa [RingHom.algebraMap_toAlgebra] using
      arakelovMulHeight_pow_finrank (K := F) (L := L) x
  rw [← hkey, ← hmul, rpow_inv_natCast_mul (arakelovMulHeight_pos x).le
    (Module.finrank_pos (R := ℚ) (M := F)).ne' (Module.finrank_pos (R := F) (M := L)).ne']

end ArakelovComp

section Basic

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]

lemma one_le_absMulHeight (x : ι → K) : 1 ≤ absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have := numberField_adjoin_range hx
    rw [absMulHeight_def hx]
    exact Real.one_le_rpow (Height.one_le_mulHeight _) (by positivity)
  · rw [absMulHeight_eq_one_of_not_isIntegral hx]

lemma absMulHeight_pos (x : ι → K) : 0 < absMulHeight x :=
  zero_lt_one.trans_le <| one_le_absMulHeight x

lemma absMulHeight_ne_zero (x : ι → K) : absMulHeight x ≠ 0 :=
  (absMulHeight_pos x).ne'

lemma absLogHeight_nonneg (x : ι → K) : 0 ≤ absLogHeight x :=
  Real.log_nonneg <| one_le_absMulHeight x

@[simp]
lemma absMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : ι → K) : absMulHeight x = 1 := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have := numberField_adjoin_range hx
    rw [absMulHeight_def hx, Height.mulHeight_eq_one_of_subsingleton, Real.one_rpow]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx]

@[simp]
lemma absLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : ι → K) : absLogHeight x = 0 := by
  simp [absLogHeight_eq_log_absMulHeight]

theorem absMulHeight_comp_le {ι' : Type*} [Finite ι'] (f : ι → ι') {x : ι' → K}
    (hx : ∀ i, IsIntegral ℚ (x i)) : absMulHeight (x ∘ f) ≤ absMulHeight x := by
  have := numberField_adjoin_range hx
  have hmem : ∀ i, x i ∈ adjoin ℚ (Set.range x) := fun i ↦ subset_adjoin ℚ _ ⟨i, rfl⟩
  rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem (x := x ∘ f) fun i ↦ hmem (f i)]
  exact Real.rpow_le_rpow (Height.mulHeight_pos _).le
    (Height.mulHeight_comp_le f fun i ↦ (⟨x i, hmem i⟩ : adjoin ℚ (Set.range x)))
    (by positivity)

theorem absLogHeight_comp_le {ι' : Type*} [Finite ι'] (f : ι → ι') {x : ι' → K}
    (hx : ∀ i, IsIntegral ℚ (x i)) : absLogHeight (x ∘ f) ≤ absLogHeight x :=
  Real.log_le_log (absMulHeight_pos _) (absMulHeight_comp_le f hx)

theorem absMulHeight_comp_equiv {ι' : Type*} [Finite ι'] (e : ι ≃ ι') (x : ι' → K) :
    absMulHeight (x ∘ e) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · refine le_antisymm (absMulHeight_comp_le e hx) ?_
    have hcomp : (x ∘ e) ∘ e.symm = x := by
      funext i
      simp
    simpa [hcomp] using absMulHeight_comp_le e.symm (x := x ∘ e) fun i ↦ hx (e i)
  · rw [absMulHeight_eq_one_of_not_isIntegral hx,
      absMulHeight_eq_one_of_not_isIntegral fun h ↦ hx fun i ↦ by simpa using h (e.symm i)]

theorem absLogHeight_comp_equiv {ι' : Type*} [Finite ι'] (e : ι ≃ ι') (x : ι' → K) :
    absLogHeight (x ∘ e) = absLogHeight x :=
  congrArg Real.log (absMulHeight_comp_equiv e x)

theorem absMulHeight_pow {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) (n : ℕ) :
    absMulHeight (x ^ n) = absMulHeight x ^ n := by
  have hmem : ∀ i, x i ∈ adjoin ℚ (Set.range x) := fun i ↦ subset_adjoin ℚ _ ⟨i, rfl⟩
  have hmem' : ∀ i, (x ^ n) i ∈ adjoin ℚ (Set.range x) := fun i ↦ pow_mem (hmem i) n
  have := numberField_adjoin_range hx
  rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem hmem',
    show (fun i ↦ (⟨(x ^ n) i, hmem' i⟩ : adjoin ℚ (Set.range x)))
      = (fun i ↦ (⟨x i, hmem i⟩ : adjoin ℚ (Set.range x))) ^ n from funext fun i ↦ Subtype.ext rfl,
    Height.mulHeight_pow, Real.rpow_pow_comm (Height.mulHeight_pos _).le]

theorem absLogHeight_pow {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) (n : ℕ) :
    absLogHeight (x ^ n) = n * absLogHeight x := by
  rw [absLogHeight, absMulHeight_pow hx, Real.log_pow, absLogHeight]

open scoped Classical in

theorem absMulHeight_eq_absMulHeight₁ (x : K) : absMulHeight ![x, 1] = absMulHeight₁ x := by
  by_cases hx : IsIntegral ℚ x
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    have hmem : ∀ i, (![x, 1] : Fin 2 → K) i ∈ ℚ⟮x⟯ := by
      intro i
      fin_cases i
      · exact mem_adjoin_simple_self ℚ x
      · exact one_mem _
    have heq : (fun i ↦ (⟨(![x, 1] : Fin 2 → K) i, hmem i⟩ : ℚ⟮x⟯))
        = ![AdjoinSimple.gen ℚ x, 1] := by
      funext i
      fin_cases i <;> exact Subtype.ext rfl
    rw [absMulHeight_eq_of_mem hmem, heq, absMulHeight₁, dite_eq_left_of_eq_true (eq_true hx),
      Height.mulHeight₁_eq_mulHeight]
  · have hne : ¬ ∀ i, IsIntegral ℚ ((![x, 1] : Fin 2 → K) i) := fun h ↦ hx (by simpa using h 0)
    rw [absMulHeight_eq_one_of_not_isIntegral hne, absMulHeight₁,
      dite_eq_right_of_eq_false (eq_false hx)]

theorem absLogHeight_eq_absLogHeight₁ (x : K) : absLogHeight ![x, 1] = absLogHeight₁ x :=
  congrArg Real.log (absMulHeight_eq_absMulHeight₁ x)

lemma one_le_absMulHeight₁ (x : K) : 1 ≤ absMulHeight₁ x :=
  absMulHeight_eq_absMulHeight₁ x ▸ one_le_absMulHeight ![x, 1]

lemma absLogHeight₁_nonneg (x : K) : 0 ≤ absLogHeight₁ x :=
  Real.log_nonneg (one_le_absMulHeight₁ x)

theorem absMulHeight₁_pow {x : K} (hx : IsIntegral ℚ x) (n : ℕ) :
    absMulHeight₁ (x ^ n) = absMulHeight₁ x ^ n := by
  rw [← absMulHeight_eq_absMulHeight₁, ← absMulHeight_eq_absMulHeight₁,
    show (![x ^ n, 1] : Fin 2 → K) = ![x, 1] ^ n from by funext i; fin_cases i <;> simp,
    absMulHeight_pow (fun i ↦ by fin_cases i; exacts [hx, isIntegral_one])]

theorem absLogHeight₁_pow {x : K} (hx : IsIntegral ℚ x) (n : ℕ) :
    absLogHeight₁ (x ^ n) = n * absLogHeight₁ x := by
  rw [absLogHeight₁, absMulHeight₁_pow hx, Real.log_pow, absLogHeight₁]

lemma absMulHeight₁_zero : absMulHeight₁ (0 : K) = 1 := by
  have ha : (0 : ℝ) < absMulHeight₁ (0 : K) := zero_lt_one.trans_le (one_le_absMulHeight₁ _)
  have h := absMulHeight₁_pow (isIntegral_zero (R := ℚ) (B := K)) 2
  rw [zero_pow two_ne_zero, pow_two] at h
  exact (mul_left_cancel₀ ha.ne' ((mul_one _).trans h)).symm

lemma absLogHeight₁_zero : absLogHeight₁ (0 : K) = 0 := by
  rw [absLogHeight₁, absMulHeight₁_zero, Real.log_one]

lemma absMulHeight₁_one : absMulHeight₁ (1 : K) = 1 := by
  have ha : (0 : ℝ) < absMulHeight₁ (1 : K) := zero_lt_one.trans_le (one_le_absMulHeight₁ _)
  have h := absMulHeight₁_pow (isIntegral_one (R := ℚ) (B := K)) 2
  rw [one_pow, pow_two] at h
  exact (mul_left_cancel₀ ha.ne' ((mul_one _).trans h)).symm

lemma absLogHeight₁_one : absLogHeight₁ (1 : K) = 0 := by
  rw [absLogHeight₁, absMulHeight₁_one, Real.log_one]

theorem absMulHeight₁_le_absMulHeight {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) {j : ι}
    (hj : x j = 1) (i : ι) : absMulHeight₁ (x i) ≤ absMulHeight x := by
  rw [← absMulHeight_eq_absMulHeight₁, show ![x i, 1] = x ∘ ![i, j] from by
    funext k; fin_cases k <;> simp [hj]]
  exact absMulHeight_comp_le _ hx

theorem absLogHeight₁_le_absLogHeight {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) {j : ι}
    (hj : x j = 1) (i : ι) : absLogHeight₁ (x i) ≤ absLogHeight x :=
  Real.log_le_log (zero_lt_one.trans_le (one_le_absMulHeight₁ (x i)))
    (absMulHeight₁_le_absMulHeight hx hj i)

theorem absMulHeight₁_comp {L : Type*} [Field L] [CharZero L] (f : K →ₐ[ℚ] L) (x : K) :
    absMulHeight₁ (f x) = absMulHeight₁ x := by
  rw [← absMulHeight_eq_absMulHeight₁, ← absMulHeight_eq_absMulHeight₁,
    show ![f x, 1] = ⇑f ∘ ![x, 1] from by funext i; fin_cases i <;> simp, absMulHeight_comp]

theorem absLogHeight₁_comp {L : Type*} [Field L] [CharZero L] (f : K →ₐ[ℚ] L) (x : K) :
    absLogHeight₁ (f x) = absLogHeight₁ x :=
  congrArg Real.log (absMulHeight₁_comp f x)

theorem absMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) (hc' : IsAlgebraic ℚ c) :
    absMulHeight (c • x) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hfin : (insert c (Set.range x)).Finite := (Set.finite_range x).insert c
    have := hfin.to_subtype
    have hfd : FiniteDimensional ℚ (adjoin ℚ (insert c (Set.range x))) :=
      finiteDimensional_adjoin fun y hy ↦ by
        rcases hy with rfl | ⟨i, rfl⟩
        · exact hc'.isIntegral
        · exact hx i
    have : NumberField (adjoin ℚ (insert c (Set.range x))) := {}
    have hcE : c ∈ adjoin ℚ (insert c (Set.range x)) := subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hxE : ∀ i, x i ∈ adjoin ℚ (insert c (Set.range x)) := fun i ↦
      subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have hcxE : ∀ i, (c • x) i ∈ adjoin ℚ (insert c (Set.range x)) := fun i ↦ mul_mem hcE (hxE i)
    have hsmul : (fun i ↦ (⟨(c • x) i, hcxE i⟩ : adjoin ℚ (insert c (Set.range x))))
        = (⟨c, hcE⟩ : adjoin ℚ (insert c (Set.range x))) •
          fun i ↦ (⟨x i, hxE i⟩ : adjoin ℚ (insert c (Set.range x))) := by
      funext i
      exact Subtype.ext rfl
    rw [absMulHeight_eq_of_mem hcxE, absMulHeight_eq_of_mem hxE, hsmul,
      Height.mulHeight_smul_eq_mulHeight _ (fun h ↦ hc (congrArg Subtype.val h))]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral]
    intro h
    refine hx fun i ↦ ?_
    have hxi : x i = c⁻¹ * (c * x i) := by field_simp
    rw [hxi]
    exact hc'.inv.isIntegral.mul (h i)

theorem absLogHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) (hc' : IsAlgebraic ℚ c) :
    absLogHeight (c • x) = absLogHeight x :=
  congrArg Real.log (absMulHeight_smul_eq x hc hc')

end Basic

end NumberField

namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Finite ι]

private lemma absMulHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K) (h : a.val = t • b.val) :
    NumberField.absMulHeight a.val = NumberField.absMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ absMulHeight_smul_eq _ ht (Algebra.IsAlgebraic.isAlgebraic t)

private lemma absLogHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K) (h : a.val = t • b.val) :
    NumberField.absLogHeight a.val = NumberField.absLogHeight b.val := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_aux a b t h]

noncomputable def absMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.absMulHeight r.val) absMulHeight_aux

noncomputable def absLogHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.absLogHeight r.val) absLogHeight_aux

lemma absMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absMulHeight (mk K x hx) = NumberField.absMulHeight x := by
  rfl

lemma absLogHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absLogHeight (mk K x hx) = NumberField.absLogHeight x := by
  rfl

lemma absLogHeight_eq_log_absMulHeight (x : Projectivization K (ι → K)) :
    absLogHeight x = log (absMulHeight x) := by
  rw [← x.mk_rep, absMulHeight_mk, absLogHeight_mk,
    NumberField.absLogHeight_eq_log_absMulHeight]

lemma one_le_absMulHeight (x : Projectivization K (ι → K)) : 1 ≤ absMulHeight x := by
  rw [← x.mk_rep, absMulHeight_mk]
  exact NumberField.one_le_absMulHeight _

lemma absMulHeight_pos (x : Projectivization K (ι → K)) : 0 < absMulHeight x :=
  zero_lt_one.trans_le <| one_le_absMulHeight x

lemma absMulHeight_ne_zero (x : Projectivization K (ι → K)) : absMulHeight x ≠ 0 :=
  (absMulHeight_pos x).ne'

lemma absLogHeight_nonneg (x : Projectivization K (ι → K)) : 0 ≤ absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight]
  exact log_nonneg x.one_le_absMulHeight

@[simp]
lemma absMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    absMulHeight x = 1 := by
  rw [← x.mk_rep, absMulHeight_mk]
  exact NumberField.absMulHeight_eq_one_of_subsingleton _

@[simp]
lemma absLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    absLogHeight x = 0 := by
  simp [absLogHeight_eq_log_absMulHeight]

lemma absMulHeight_eq [NumberField K] (x : Projectivization K (ι → K)) :
    absMulHeight x = Projectivization.mulHeight x ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [← x.mk_rep, absMulHeight_mk, mulHeight_mk, NumberField.absMulHeight_eq]

end Projectivization

namespace NumberField

end NumberField

end
