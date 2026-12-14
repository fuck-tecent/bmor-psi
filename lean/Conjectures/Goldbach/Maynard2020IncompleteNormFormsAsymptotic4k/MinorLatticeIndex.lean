import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelReduction

namespace MaynardTypeIIMinorIdeal

open Finset

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def maxMinorIdeal (A : Matrix I J R) : Ideal R :=
  Ideal.span (Set.range (fun j : I → J => (A.submatrix id j).det))

theorem det_submatrix_mul [Fintype J] (A : Matrix I J R) (C : Matrix J J R) (j : I → J) :
    ((A*C).submatrix id j).det =
      ∑ f : I → J, (∏ i : I, C (f i) (j i)) * (A.submatrix id f).det := by
  classical
  calc
    _ = ∑ f : I → J, ∑ σ : Equiv.Perm I,
        ((σ.sign : ℤ) : R) * ∏ i : I, A (σ i) (f i) * C (f i) (j i) := by
      simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        prod_univ_sum, mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Matrix.det_apply', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id_eq]
      ring

theorem maxMinorIdeal_mul_le [Fintype J] (A : Matrix I J R) (C : Matrix J J R) :
    maxMinorIdeal (A*C) ≤ maxMinorIdeal A := by
  classical
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change ((A*C).submatrix id j).det ∈ maxMinorIdeal A
  rw [det_submatrix_mul A C j]
  apply Ideal.sum_mem
  intro f _
  exact (maxMinorIdeal A).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self f))

theorem maxMinorIdeal_mul_eq [Fintype J] [DecidableEq J]
    (A : Matrix I J R) (C : Matrix J J R) (hC : IsUnit C) :
    maxMinorIdeal (A*C) = maxMinorIdeal A := by
  obtain ⟨u,rfl⟩ := hC
  refine le_antisymm (maxMinorIdeal_mul_le A _) ?_
  have h := maxMinorIdeal_mul_le (A*(u : Matrix J J R)) (↑u⁻¹ : Matrix J J R)
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using h

theorem det_noninjective_zero (A : Matrix I J R) {f : I → J} (hf : ¬Function.Injective f) :
    (A.submatrix id f).det = 0 := by
  classical
  obtain ⟨i,j,he,hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    rw [Function.Injective] at hf
    push Not at hf
    exact hf
  apply Matrix.det_zero_of_column_eq hne
  intro l
  simp only [Matrix.submatrix_apply, he]

theorem maxMinorIdeal_eq_span_embeddings (A : Matrix I J R) :
    maxMinorIdeal A = Ideal.span (Set.range fun j : I ↪ J => (A.submatrix id j).det) := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨f,rfl⟩
    by_cases hi : Function.Injective f
    · exact Ideal.subset_span ⟨⟨f,hi⟩,rfl⟩
    · change (A.submatrix id f).det ∈ Ideal.span _
      rw [det_noninjective_zero A hi]
      exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact Ideal.subset_span ⟨f,rfl⟩

theorem common_dvd_iff_ideal_le (A : Matrix I J R) (r : R) :
    (∀ j : I ↪ J, r ∣ (A.submatrix id j).det) ↔ maxMinorIdeal A ≤ Ideal.span {r} := by
  rw [maxMinorIdeal_eq_span_embeddings, Ideal.span_le]
  constructor
  · intro h _ hy
    obtain ⟨j,rfl⟩ := hy
    exact Ideal.mem_span_singleton.mpr (h j)
  · intro h j
    exact Ideal.mem_span_singleton.mp (h (Set.mem_range_self j))

theorem common_dvd_mul_iff [Fintype J] [DecidableEq J] (A : Matrix I J R)
    (C : Matrix J J R) (hC : IsUnit C) (r : R) :
    (∀ j : I ↪ J, r ∣ ((A*C).submatrix id j).det) ↔ ∀ j : I ↪ J, r ∣ (A.submatrix id j).det := by
  rw [common_dvd_iff_ideal_le, common_dvd_iff_ideal_le, maxMinorIdeal_mul_eq A C hC]

end MaynardTypeIIMinorIdeal

namespace MaynardMinorIndex

open Finset Matrix Module MaynardLattice

variable {ι κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]

noncomputable def minorGcd (U : Matrix κ η ℤ) : ℕ :=
  (univ : Finset (κ ↪ η)).gcd (fun f => (U.submatrix id f).det.natAbs)

omit [DecidableEq η] in
theorem dvd_minorGcd_iff (U : Matrix κ η ℤ) (a : ℕ) :
    a ∣ minorGcd U ↔ ∀ j : κ ↪ η, (a : ℤ) ∣ (U.submatrix id j).det := by
  classical
  unfold minorGcd
  simp only [Finset.dvd_gcd_iff,mem_univ,forall_true_left,Int.natCast_dvd]

omit [DecidableEq η] in
theorem dvd_minorGcd_iff_mod (U : Matrix κ η ℤ) (q : ℕ) :
    q ∣ minorGcd U ↔ ∀ j : κ ↪ η,
      (((U.map (Int.castRingHom (ZMod q))).submatrix id j).det : ZMod q) = 0 := by
  rw [dvd_minorGcd_iff]
  apply forall_congr'
  intro j
  have he : ((U.map (Int.castRingHom (ZMod q))).submatrix id j).det = ((U.submatrix id j).det : ZMod q) :=
    (Int.cast_det _).symm
  rw [he,ZMod.intCast_zmod_eq_zero_iff_dvd]

omit [DecidableEq η] in
theorem det_rect_mul {R : Type*} [CommRing R] (U : Matrix κ η R) (C : Matrix η κ R) :
    (U*C).det = ∑ f : κ → η, (∏ i : κ, C (f i) i)*(U.submatrix id f).det := by
  classical
  calc
    _ = ∑ f : κ → η, ∑ σ : Equiv.Perm κ,
        ((σ.sign : ℤ) : R) * ∏ i : κ, U (σ i) (f i) * C (f i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Matrix.det_apply', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id_eq]
      ring

noncomputable def imageColumns (U : Matrix κ η ℤ) (bV : Basis κ ℤ U.mulVecLin.range) : Matrix κ κ ℤ :=
  fun i j => (bV j).val i

omit [DecidableEq κ] in
theorem image_factorizations (U : Matrix κ η ℤ) (bV : Basis κ ℤ U.mulVecLin.range) :
    ∃ B : Matrix κ η ℤ, ∃ C : Matrix η κ ℤ, imageColumns U bV * B = U ∧ U*C = imageColumns U bV := by
  classical
  let col (j : η) : U.mulVecLin.range := ⟨U.col j, ⟨Pi.single j 1, U.mulVec_single_one j⟩⟩
  let B : Matrix κ η ℤ := fun i j => bV.repr (col j) i
  choose c hc using fun j : κ => (bV j).property
  let C : Matrix η κ ℤ := fun i j => c j i
  refine ⟨B,C,?_,?_⟩
  · ext i j
    change (∑ l, (bV l).val i * (bV.repr (col j)) l) = U i j
    have hh := congrArg (fun v : U.mulVecLin.range => v.val i) (bV.sum_repr (col j))
    simpa only [Submodule.coe_sum,Finset.sum_apply,
      SetLike.val_smul,Pi.smul_apply,smul_eq_mul,col,Matrix.col_apply,mul_comm] using hh
  · ext i j
    exact congrFun (hc j) i

theorem minorGcd_eq_image_det (U : Matrix κ η ℤ) (bV : Basis κ ℤ U.mulVecLin.range) :
    minorGcd U = (imageColumns U bV).det.natAbs := by
  classical
  obtain ⟨B,C,hB,hC⟩ := image_factorizations U bV
  let V := imageColumns U bV
  apply Nat.dvd_antisymm
  · apply Int.natCast_dvd.mp
    rw [←hC,det_rect_mul]
    apply Finset.dvd_sum
    intro f _
    by_cases hf : Function.Injective f
    · exact dvd_mul_of_dvd_right ((dvd_minorGcd_iff U _).mp (dvd_refl _) ⟨f,hf⟩) _
    · rw [MaynardTypeIIMinorIdeal.det_noninjective_zero U hf,mul_zero]
      exact dvd_zero _
  · apply Finset.dvd_gcd
    intro j _
    apply Int.natAbs_dvd_natAbs.mpr
    have he : U.submatrix id j = V * B.submatrix id j := by
      rw [←hB]
      rfl
    rw [he,Matrix.det_mul]
    exact dvd_mul_right _ _

theorem kernelCovolume_mul_minorGcd [Fintype ι] [DecidableEq ι]
    (e : ι ⊕ κ ≃ η) (U : Matrix κ η ℤ) (bK : Basis ι ℤ U.mulVecLin.ker)
    (bV : Basis κ ℤ U.mulVecLin.range) :
    kernelCovolume U bK * (minorGcd U : ℝ) = Real.sqrt (((U*U.transpose).det : ℤ) : ℝ) := by
  rw [minorGcd_eq_image_det U bV, kernelCovolume_factor e U bK bV, Nat.cast_natAbs, Int.cast_abs]
  rfl

end MaynardMinorIndex
