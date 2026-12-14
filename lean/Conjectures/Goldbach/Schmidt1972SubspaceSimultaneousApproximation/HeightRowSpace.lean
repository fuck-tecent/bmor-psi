import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightSubspace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightMatrix

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.RowSpace
section

namespace Matrix

open Module Submodule exteriorPower

section Minors

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem plucker_row_eq_det_submatrix (A : Matrix (Fin m) ι R) (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

theorem plucker_row_eq_det_submatrix_orderIso (A : Matrix (Fin m) ι R)
    (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id fun j ↦
        (((s : Finset ι).orderIsoOfFin (Set.powersetCard.card_eq s) j : ι))).det := by
  rw [plucker_row_eq_det_submatrix]
  simp only [Finset.coe_orderIsoOfFin_apply]

end Minors

section RowOps

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}

theorem row_mul_eq_comp (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    (U * A).row = ⇑A.vecMulLinear ∘ U.row :=
  rfl

theorem row_one_eq_basisFun :
    (1 : Matrix (Fin m) (Fin m) R).row = ⇑(Pi.basisFun R (Fin m)) := by
  funext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem ιMulti_row_eq_det_smul (U : Matrix (Fin m) (Fin m) R) :
    ιMulti R m U.row = U.det • ιMulti R m (1 : Matrix (Fin m) (Fin m) R).row := by
  refine (plucker_eq_smul_iff ..).1 ?_
  funext s
  rw [plucker_fin_eq_det, Pi.smul_apply, plucker_fin_eq_det, smul_eq_mul,
    show of U.row = U from rfl, show of (1 : Matrix (Fin m) (Fin m) R).row = 1 from rfl,
    det_one, mul_one]

theorem ιMulti_row_mul (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    ιMulti R m (U * A).row = U.det • ιMulti R m A.row := by
  rw [row_mul_eq_comp U, ← map_apply_ιMulti, ιMulti_row_eq_det_smul U, map_smul,
    map_apply_ιMulti, ← row_mul_eq_comp 1, Matrix.one_mul]

end RowOps

section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem plucker_row_mul (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    plucker m (U * A).row = U.det • plucker m A.row :=
  (plucker_eq_smul_iff ..).2 (ιMulti_row_mul U A)

end Plucker

section Span

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in

theorem span_range_row_mul_le (U : Matrix n n R) (A : Matrix n ι R) :
    span R (Set.range (U * A).row) ≤ span R (Set.range A.row) := by
  rw [← range_vecMulLinear A, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨U.row i, rfl⟩

theorem span_range_row_mul {U : Matrix n n R} (hU : IsUnit U.det)
    (A : Matrix n ι R) :
    span R (Set.range (U * A).row) = span R (Set.range A.row) := by
  refine le_antisymm (span_range_row_mul_le U A) ?_
  calc span R (Set.range A.row)
      = span R (Set.range (U⁻¹ * (U * A)).row) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul U hU, Matrix.one_mul]
    _ ≤ span R (Set.range (U * A).row) := span_range_row_mul_le _ _

@[simp]
theorem span_range_row_one : span R (Set.range (1 : Matrix (Fin m) (Fin m) R).row) = ⊤ := by
  rw [row_one_eq_basisFun]
  exact (Pi.basisFun R (Fin m)).span_eq

theorem span_range_row_eq_top_of_isUnit {U : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det) :
    span R (Set.range U.row) = ⊤ := by
  have h := span_range_row_mul hU (1 : Matrix (Fin m) (Fin m) R)
  rwa [Matrix.mul_one, span_range_row_one] at h

end Span

section Rank

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}

theorem linearIndependent_row_iff_rank_eq (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ A.rank = m := by
  rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank]
  exact eq_comm

theorem exists_submatrix_row_linearIndependent (A : Matrix (Fin m) ι K) :
    ∃ (R : ℕ) (f : Fin R → Fin m), A.rank = R ∧
      LinearIndependent K (A.submatrix f id).row ∧
      span K (Set.range (A.submatrix f id).row) = span K (Set.range A.row) := by
  classical
  obtain ⟨b, -, -, hsp, hind⟩ :=
    exists_linearIndepOn_extension (K := K) (v := A.row) (linearIndepOn_empty K A.row)
      (Set.empty_subset (Set.univ : Set (Fin m)))
  set s : Finset (Fin m) := b.toFinset with hs
  set R : ℕ := s.card with hR
  set E : Fin R ≃ ↥b :=
    (s.orderIsoOfFin hR.symm).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ Set.mem_toFinset)
    with hE
  have hindB : LinearIndependent K (A.submatrix (fun i ↦ (E i : Fin m)) id).row :=
    hind.comp E E.injective
  have hrange : Set.range (fun i : Fin R ↦ ((E i : Fin m))) = b := by
    rw [show (fun i : Fin R ↦ ((E i : Fin m))) = Subtype.val ∘ E from rfl,
      Set.range_comp, E.range_eq_univ, Set.image_univ, Subtype.range_coe]
  have himg : Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row = A.row '' b := by
    rw [show (A.submatrix (fun i ↦ (E i : Fin m)) id).row
        = A.row ∘ (fun i : Fin R ↦ ((E i : Fin m))) from rfl, Set.range_comp, hrange]
  have hspanB : span K (Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row)
      = span K (Set.range A.row) := by
    rw [himg]
    refine le_antisymm (span_mono ?_) (span_le.2 ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    · rw [← Set.image_univ]
      exact hsp
  refine ⟨R, fun i ↦ (E i : Fin m), ?_, hindB, hspanB⟩
  rw [rank_eq_finrank_span_row, ← hspanB, finrank_span_eq_card hindB, Fintype.card_fin]

theorem linearIndependent_row_iff_plucker_row_ne_zero [LinearOrder ι] (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ plucker m A.row ≠ 0 := by
  rw [ne_eq, plucker_eq_zero_iff, not_not]

end Rank

section Height

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

theorem mulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).mulHeight =
      Height.mulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.mulHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

theorem logHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).logHeight =
      Height.logHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.logHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

theorem mulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).mulHeight = (span K (Set.range A.row)).mulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem logHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).logHeight = (span K (Set.range A.row)).logHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem mulHeight_plucker_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    Height.mulHeight (plucker m (U * A).row) = Height.mulHeight (plucker m A.row) := by
  rw [plucker_row_mul, Height.mulHeight_smul_eq_mulHeight _ hU.ne_zero]

theorem logHeight_plucker_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    Height.logHeight (plucker m (U * A).row) = Height.logHeight (plucker m A.row) :=
  congrArg Real.log (mulHeight_plucker_row_mul hU A)

end Height

section ArakelovHeight

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

theorem arakelovMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovMulHeight =
      NumberField.arakelovMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovMulHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

theorem arakelovLogHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovLogHeight =
      NumberField.arakelovLogHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovLogHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

theorem arakelovMulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).arakelovMulHeight =
      (span K (Set.range A.row)).arakelovMulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem arakelovLogHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).arakelovLogHeight =
      (span K (Set.range A.row)).arakelovLogHeight :=
  congrArg _ (span_range_row_mul hU A)

end ArakelovHeight

section AbsoluteHeight

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

theorem absMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).absMulHeight =
      NumberField.absMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.absMulHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

theorem absLogHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).absLogHeight =
      NumberField.absLogHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.absLogHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

theorem absMulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).absMulHeight = (span K (Set.range A.row)).absMulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem absLogHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).absLogHeight = (span K (Set.range A.row)).absLogHeight :=
  congrArg _ (span_range_row_mul hU A)

end AbsoluteHeight

end Matrix

section Examples

open Matrix Submodule exteriorPower

example :
    plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{0, 1}, Set.powersetCard.mem_iff.2 (by decide)⟩ = 1 ∧
      plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{0, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩ = 3 ∧
      plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{1, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩ = -2 := by
  have h01 : ⇑(({0, 1} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![0, 1] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  have h02 : ⇑(({0, 2} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![0, 2] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  have h12 : ⇑(({1, 2} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![1, 2] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.plucker_row_eq_det_submatrix, h01, Matrix.det_fin_two]
    norm_num
  · rw [Matrix.plucker_row_eq_det_submatrix, h02, Matrix.det_fin_two]
    norm_num
  · rw [Matrix.plucker_row_eq_det_submatrix, h12, Matrix.det_fin_two]
    norm_num

example : ∃ U A : Matrix (Fin 2) (Fin 2) ℚ, IsUnit U.det ∧
    (span ℚ (Set.range (U * A).row)).mulHeight = (span ℚ (Set.range A.row)).mulHeight ∧
    Matrix.mulHeight (U * A) ≠ Matrix.mulHeight A := by
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℚ, ∀ i j, U i j = ![![1, 0], ![3, 1]] i j :=
    ⟨Matrix.of ![![1, 0], ![3, 1]], fun _ _ ↦ rfl⟩
  have hU : IsUnit U.det := by
    rw [Matrix.det_fin_two]
    simp only [hUdef]
    norm_num
  have h1 : Matrix.mulHeight (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    have hx : Matrix.mulHeight (1 : Matrix (Fin 2) (Fin 2) ℚ)
        = Height.mulHeight (((↑) : ℤ → ℚ) ∘
          fun q : Fin 2 × Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) := by
      refine congrArg Height.mulHeight (funext fun q ↦ ?_)
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp
    have hs : (⨆ q : Fin 2 × Fin 2, |(1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2|) = 1 := by
      refine le_antisymm (ciSup_le fun q ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) (0, 0) (by simp))
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp
    rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
    norm_num
  have h3 : Matrix.mulHeight U = 3 := by
    have hx : Matrix.mulHeight U = Height.mulHeight (((↑) : ℤ → ℚ) ∘
        fun q : Fin 2 × Fin 2 ↦ (![![1, 0], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) := by
      refine congrArg Height.mulHeight (funext fun q ↦ ?_)
      obtain ⟨i, j⟩ := q
      rw [hUdef]
      fin_cases i <;> fin_cases j <;> simp
    have hs : (⨆ q : Fin 2 × Fin 2, |(![![1, 0], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2|)
        = 3 := by
      refine le_antisymm (ciSup_le fun q ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) (1, 0) (by norm_num))
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
    norm_num
  refine ⟨U, 1, hU, Matrix.mulHeight_span_range_row_mul hU 1, ?_⟩
  rw [Matrix.mul_one, h1, h3]
  norm_num

example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {m : ℕ} (A : Matrix (Fin m) ι K) (hA : LinearIndependent K A.row)
    {U : Matrix (Fin m) (Fin m) K} (hU : IsUnit U.det) :
    (span K (Set.range A.row)).mulHeight = Height.mulHeight (plucker m A.row) ∧
      (span K (Set.range (U * A).row)).mulHeight = (span K (Set.range A.row)).mulHeight ∧
      LinearMap.range A.vecMulLinear = span K (Set.range A.row) :=
  ⟨Submodule.mulHeight_span_range hA, Matrix.mulHeight_span_range_row_mul hU A,
    range_vecMulLinear A⟩

end Examples

end
