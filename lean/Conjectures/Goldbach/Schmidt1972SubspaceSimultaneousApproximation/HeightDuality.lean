import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightRowSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Duality
section

open Finset Module Set.powersetCard exteriorPower

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}

theorem mulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    mulHeight y = mulHeight x := by
  have hv (v : AbsoluteValue K ℝ) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi, v.map_neg]
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [mulHeight_eq hx, mulHeight_eq hy]
    congr 1
    · exact congrArg Multiset.prod (Multiset.map_congr rfl fun v _ ↦ iSup_congr (hv v))
    · exact finprod_congr fun v ↦ iSup_congr (hv v.val)

theorem logHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    logHeight y = logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_eq_of_forall_eq_or_eq_neg h]

end Height

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}

section Arakelov

variable [NumberField K] [Fintype ι]

theorem arakelovMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovMulHeight y = arakelovMulHeight x := by
  have hinf (v : InfinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; exact v.1.map_neg _
  have hfin (v : FinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; simp
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hy]
    congr 1
    · exact Finset.prod_congr rfl fun v _ ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [hinf v i]]
    · exact finprod_congr fun v ↦ iSup_congr (hfin v)

theorem arakelovLogHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovLogHeight y = arakelovLogHeight x := by
  rw [arakelovLogHeight, arakelovLogHeight, arakelovMulHeight_eq_of_forall_eq_or_eq_neg h]

end Arakelov

section Absolute

variable [CharZero K] [Finite ι]

theorem absMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    absMulHeight y = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hmem (i : ι) : y i ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rcases h i with hi | hi
      · exact hi ▸ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
      · exact hi ▸ neg_mem (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
    have hmemx (i : ι) : x i ∈ IntermediateField.adjoin ℚ (Set.range x) :=
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range x)) :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
        obtain ⟨i, rfl⟩ := hz; exact hx i
    have : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := {}
    rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem hmemx]
    refine congrArg (· ^ _) (Height.mulHeight_eq_of_forall_eq_or_eq_neg fun i ↦ ?_)
    rcases h i with hi | hi
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext hi)
  · have hy : ¬ ∀ i, IsIntegral ℚ (y i) := fun hy ↦ hx fun i ↦ by
      rcases h i with hi | hi
      · exact hi ▸ hy i
      · have := (hy i).neg
        rwa [hi, neg_neg] at this
    rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral hy]

theorem absLogHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    absLogHeight y = absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight, absLogHeight_eq_log_absMulHeight,
    absMulHeight_eq_of_forall_eq_or_eq_neg h]

end Absolute

end NumberField

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {k l : ℕ}

private lemma mul_eq_submatrix_mul_submatrix {m p r : Type*} [Fintype r]
    (X : Matrix m ι R) (Y : Matrix ι p R) (e : r ≃ ι) :
    X * Y = X.submatrix id e * Y.submatrix e id := by
  rw [Matrix.submatrix_mul_equiv X Y id e id, Matrix.submatrix_id_id]

variable [LinearOrder ι]

private noncomputable def enumEquiv {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    Fin k ⊕ Fin l ≃ ι :=
  (Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv
    ((sᶜ.orderIsoOfFin hsc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))

private lemma enumEquiv_inl {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (a : Fin k) :
    enumEquiv hs hsc (Sum.inl a) = s.orderEmbOfFin hs a :=
  Finset.coe_orderIsoOfFin_apply s hs a

private lemma enumEquiv_inr {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (b : Fin l) :
    enumEquiv hs hsc (Sum.inr b) = sᶜ.orderEmbOfFin hsc b :=
  Finset.coe_orderIsoOfFin_apply sᶜ hsc b

private theorem det_submatrix_inl_eq_mul (C D : Matrix (Fin k ⊕ Fin l) ι R) (hCD : C * Dᵀ = 1)
    {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det
      = (C.submatrix id (enumEquiv hs hsc)).det *
          ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc)).det := by
  classical
  have hdual (r c : Fin k ⊕ Fin l) :
      ∑ i, C r i * D c i = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) r c := by
    rw [← hCD, Matrix.mul_apply]
    rfl
  set E : Matrix ι (Fin k ⊕ Fin l) R :=
    Matrix.of fun i r ↦ Sum.elim (fun a ↦ if i = s.orderEmbOfFin hs a then 1 else 0)
      (fun b ↦ D (Sum.inr b) i) r with hE
  have hCE : C * E = Matrix.fromBlocks
      ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)) 0
      ((C.submatrix Sum.inr id).submatrix id (s.orderEmbOfFin hs)) 1 := by
    ext r c
    rcases c with a | b
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, mul_ite, Finset.sum_ite_eq' Finset.univ]
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, hdual _ (Sum.inr b), Matrix.one_apply]
  have hEσ : E.submatrix (enumEquiv hs hsc) id = Matrix.fromBlocks 1
      (Matrix.of fun a' b ↦ D (Sum.inr b) (s.orderEmbOfFin hs a')) 0
      ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc))ᵀ := by
    ext r c
    rcases r with a' | b' <;> rcases c with a | b
    · simp only [Matrix.submatrix_apply, id_eq, enumEquiv_inl, hE, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ (s.orderEmbOfFin hs).injective h, fun h ↦ by rw [h]⟩ rfl rfl
    · simp [hE, enumEquiv_inl]
    · have hne : sᶜ.orderEmbOfFin hsc b' ≠ s.orderEmbOfFin hs a := by
        intro hcon
        have h1 : sᶜ.orderEmbOfFin hsc b' ∈ sᶜ := sᶜ.orderEmbOfFin_mem hsc b'
        rw [hcon, Finset.mem_compl] at h1
        exact h1 (s.orderEmbOfFin_mem hs a)
      simp [hE, enumEquiv_inr, hne]
    · simp [hE, enumEquiv_inr, Matrix.transpose_apply]
  have hdet : (C * E).det = ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det := by
    rw [hCE, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [← hdet, mul_eq_submatrix_mul_submatrix C E (enumEquiv hs hsc), Matrix.det_mul, hEσ,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]

end Matrix

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype ι] in

private lemma det_submatrix_equiv_eq_or_eq_neg (X : Matrix r ι K) (e₁ e₂ : r ≃ ι) :
    (X.submatrix id e₁).det = (X.submatrix id e₂).det ∨
      (X.submatrix id e₁).det = -(X.submatrix id e₂).det := by
  have h : X.submatrix id e₁ = (X.submatrix id e₂).submatrix id (e₁.trans e₂.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with hs | hs <;> rw [hs] <;> simp

private lemma isUnit_det_submatrix_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) (e : r ≃ ι) : IsUnit (C.submatrix id e).det :=
  IsUnit.of_mul_eq_one ((Dᵀ).submatrix e id).det <| by
    rw [← Matrix.det_mul, ← mul_eq_submatrix_mul_submatrix, hCD, Matrix.det_one]

omit [Fintype r] in

private lemma linearIndependent_row_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) : LinearIndependent K C.row := by
  refine linearIndependent_iff'.2 fun t g hg i hi ↦ ?_
  have h := congrArg (· ⬝ᵥ D.row i) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [show C.row j ⬝ᵥ D.row i = (C * Dᵀ) j i from rfl, hCD]] at h
  simpa [Matrix.one_apply, Finset.sum_ite_eq' t, hi] using h

private lemma eq_sum_dotProduct_smul_row {C D : Matrix r ι K} (hCD : C * Dᵀ = 1)
    (hcard : Fintype.card r = Fintype.card ι) (x : ι → K) :
    x = ∑ j, (C.row j ⬝ᵥ x) • D.row j := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  have hsq : (Dᵀ.submatrix e id) * (C.submatrix id e) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [← mul_eq_submatrix_mul_submatrix, hCD]
  have hDC : Dᵀ * C = 1 := by
    have hsub : (Dᵀ * C).submatrix e e = (Dᵀ.submatrix e id) * (C.submatrix id e) := by
      ext a b
      simp [Matrix.mul_apply]
    have h : (Dᵀ * C).submatrix e e = (1 : Matrix ι ι K).submatrix e e := by
      rw [hsub, hsq, Matrix.submatrix_one_equiv]
    have h2 := congrArg (fun M ↦ M.submatrix e.symm e.symm) h
    simpa [Matrix.submatrix_submatrix] using h2
  funext i
  have hx : x i = ∑ a, (Dᵀ * C) i a * x a := by
    rw [hDC]
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  rw [hx, Finset.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.row, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

end Matrix

namespace Submodule

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {k l : ℕ}

theorem mem_comap_piEquiv_dualAnnihilator {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ↔ ∀ v ∈ V, v ⬝ᵥ x = 0 := by
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  refine forall₂_congr fun v _ ↦ ?_
  rw [show ((Module.piEquiv ι K K).toLinearMap x) v = Module.piEquiv ι K K x v from rfl,
    Module.piEquiv_apply_apply]
  simp [dotProduct]

omit [Fintype ι] in

theorem comap_piEquiv_dualAnnihilator_eq_map [Finite ι] (V : Submodule K (ι → K)) :
    V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap
      = V.dualAnnihilator.map (Module.piEquiv ι K K).symm.toLinearMap := by
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  refine ⟨fun h ↦ ⟨Module.piEquiv ι K K x, h, (Module.piEquiv ι K K).symm_apply_apply x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rwa [show (Module.piEquiv ι K K).toLinearMap ((Module.piEquiv ι K K).symm.toLinearMap y) = y from
    (Module.piEquiv ι K K).apply_symm_apply y]

private lemma span_le_ker_piEquiv {s : Set (ι → K)} {x : ι → K} (h : ∀ v ∈ s, v ⬝ᵥ x = 0) :
    span K s ≤ LinearMap.ker (Module.piEquiv ι K K x) := by
  rw [Submodule.span_le]
  intro v hv
  simpa only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul,
    dotProduct] using h v hv

private lemma exists_dual_matrices (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ C D : Matrix (Fin k ⊕ Fin l) ι K, C * Dᵀ = 1 ∧
      span K (Set.range (C.submatrix Sum.inl id).row) = V := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  have hWrank : finrank K W = l := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hk, Module.finrank_pi] at h
    omega
  let bV := Module.finBasisOfFinrankEq K V hk
  let bW := Module.finBasisOfFinrankEq K W hWrank
  let c : Module.Basis (Fin k ⊕ Fin l) K (ι → K) :=
    (bV.prod bW).map (V.prodEquivOfIsCompl W hW)
  have hcl (a : Fin k) : c (Sum.inl a) = (bV a : ι → K) := by
    simp only [c, Module.Basis.map_apply]
    rw [show (bV.prod bW) (Sum.inl a) = ((bV a : V), (0 : W)) from
      Prod.ext (bV.prod_apply_inl_fst bW a) (bV.prod_apply_inl_snd bW a)]
    simp [V.coe_prodEquivOfIsCompl' W hW ((bV a : V), (0 : W))]
  refine ⟨Matrix.of fun r ↦ (c r), Matrix.of fun s i ↦ c.coord s (Pi.basisFun K ι i), ?_, ?_⟩
  · ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ i, c r i * c.coord s (Pi.basisFun K ι i) = c.coord s (c r) := by
      conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (c r)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, Pi.basisFun_repr]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  · have hrange : Set.range ((Matrix.of fun r ↦ (c r) : Matrix (Fin k ⊕ Fin l) ι K).submatrix
        Sum.inl id).row = V.subtype '' (Set.range bV) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun a ↦ hcl a)
    rw [hrange, Submodule.span_image, bV.span_eq, Submodule.map_top,
      Submodule.range_subtype]

variable [LinearOrder ι]

omit [LinearOrder ι] in

private lemma span_range_inr_row_eq {V : Submodule K (ι → K)} {C D : Matrix (Fin k ⊕ Fin l) ι K}
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
    (hV : span K (Set.range (C.submatrix Sum.inl id).row) = V) :
    span K (Set.range (D.submatrix Sum.inr id).row)
      = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
  have hdual (r t : Fin k ⊕ Fin l) :
      C.row r ⬝ᵥ D.row t = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) r t := by
    rw [← hCD]
    rfl
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_comap_piEquiv_dualAnnihilator]
    intro v hv
    rw [← hV] at hv
    have hker := span_le_ker_piEquiv (s := Set.range (C.submatrix Sum.inl id).row)
      (x := (D.submatrix Sum.inr id).row b) (fun y hy ↦ ?_) hv
    · simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct]
        using hker
    · obtain ⟨a, rfl⟩ := hy
      rw [show (C.submatrix Sum.inl id).row a ⬝ᵥ (D.submatrix Sum.inr id).row b
        = C.row (Sum.inl a) ⬝ᵥ D.row (Sum.inr b) from rfl, hdual]
      simp
  · rw [mem_comap_piEquiv_dualAnnihilator] at hx
    have hzero (a : Fin k) : C.row (Sum.inl a) ⬝ᵥ x = 0 :=
      hx _ (hV ▸ Submodule.subset_span ⟨a, rfl⟩)
    have hmem : (∑ j, (C.row j ⬝ᵥ x) • D.row j)
        ∈ span K (Set.range (D.submatrix Sum.inr id).row) := by
      rw [Fintype.sum_sum_type]
      simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    rwa [← Matrix.eq_sum_dotProduct_smul_row hCD hcard x] at hmem

theorem exists_plucker_eq_plucker_compl (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ (v : Fin k → (ι → K)) (w : Fin l → (ι → K)) (c : K), c ≠ 0 ∧
      LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        exteriorPower.plucker k v s
            = c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s) ∨
          exteriorPower.plucker k v s
            = -(c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s)) := by
  classical
  obtain ⟨C, D, hCD, hV⟩ := exists_dual_matrices V hk hlk
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq hcard
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  refine ⟨(C.submatrix Sum.inl id).row, (D.submatrix Sum.inr id).row, (C.submatrix id e₀).det,
    (Matrix.isUnit_det_submatrix_of_mul_transpose_eq_one hCD e₀).ne_zero,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hCD).comp _ Sum.inl_injective,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _ Sum.inr_injective,
    hV, span_range_inr_row_eq hCD hlk hV, fun s ↦ ?_⟩
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.det_submatrix_inl_eq_mul C D hCD hs hsc]
  rcases Matrix.det_submatrix_equiv_eq_or_eq_neg C (Matrix.enumEquiv hs hsc) e₀ with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Submodule

namespace Submodule

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

private lemma exists_plucker_pair (V : Submodule K (ι → K)) :
    ∃ (k l : ℕ) (hlk : l + k = Fintype.card ι) (v : Fin k → (ι → K)) (w : Fin l → (ι → K))
      (c : K), c ≠ 0 ∧ LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        plucker k v s = c * plucker l w (Set.powersetCard.compl hlk s) ∨
          plucker k v s = -(c * plucker l w (Set.powersetCard.compl hlk s)) := by
  have hle : Module.finrank K V ≤ Fintype.card ι := by
    have h := V.finrank_le (R := K)
    rwa [Module.finrank_pi] at h
  obtain ⟨v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V (l := Fintype.card ι - Module.finrank K V) rfl (by omega)
  exact ⟨_, _, _, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩

section Relative

variable [Height.AdmissibleAbsValues K]

theorem mulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, mulHeight_span_range hv, mulHeight_span_range hw,
    Height.mulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    Height.mulHeight_smul_eq_mulHeight _ hc, Height.mulHeight_comp_equiv]

theorem logHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).logHeight = V.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_comap_piEquiv_dualAnnihilator]

end Relative

section Arakelov

variable [NumberField K]

theorem arakelovMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovMulHeight =
      V.arakelovMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, arakelovMulHeight_span_range hv, arakelovMulHeight_span_range hw,
    NumberField.arakelovMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.arakelovMulHeight_smul_eq _ hc, NumberField.arakelovMulHeight_comp_equiv]

theorem arakelovLogHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovLogHeight =
      V.arakelovLogHeight := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_comap_piEquiv_dualAnnihilator]

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem absMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).absMulHeight =
      V.absMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, absMulHeight_span_range hv, absMulHeight_span_range hw,
    NumberField.absMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.absMulHeight_smul_eq _ hc (Algebra.IsAlgebraic.isAlgebraic c),
    NumberField.absMulHeight_comp_equiv]

theorem absLogHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).absLogHeight =
      V.absLogHeight := by
  rw [absLogHeight_eq_log_absMulHeight, absLogHeight_eq_log_absMulHeight,
    absMulHeight_comap_piEquiv_dualAnnihilator]

end Absolute

end Submodule

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

theorem eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero
    {V W : Submodule K (ι → K)} (h : ∀ x, x ∈ W ↔ ∀ v ∈ V, v ⬝ᵥ x = 0) :
    W = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap :=
  SetLike.ext fun x ↦ (h x).trans mem_comap_piEquiv_dualAnnihilator.symm

end Submodule

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : Type*}

omit [LinearOrder ι] in

theorem ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator (A : Matrix m ι K) :
    LinearMap.ker A.mulVecLin =
      (Submodule.span K (Set.range A.row)).dualAnnihilator.comap
        (Module.piEquiv ι K K).toLinearMap := by
  refine Submodule.eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero fun x ↦ ?_
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hker := Submodule.span_le_ker_piEquiv (s := Set.range A.row) (x := x)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact congrFun h i) hv
  simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct] using hker

section Relative

variable [Height.AdmissibleAbsValues K]

theorem mulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).mulHeight = (Submodule.span K (Set.range A.row)).mulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.mulHeight_comap_piEquiv_dualAnnihilator]

theorem logHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).logHeight = (Submodule.span K (Set.range A.row)).logHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.logHeight_comap_piEquiv_dualAnnihilator]

end Relative

section Arakelov

variable [NumberField K]

theorem arakelovMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovMulHeight =
      (Submodule.span K (Set.range A.row)).arakelovMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovMulHeight_comap_piEquiv_dualAnnihilator]

theorem arakelovLogHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovLogHeight =
      (Submodule.span K (Set.range A.row)).arakelovLogHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovLogHeight_comap_piEquiv_dualAnnihilator]

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem absMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).absMulHeight =
      (Submodule.span K (Set.range A.row)).absMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.absMulHeight_comap_piEquiv_dualAnnihilator]

theorem absLogHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).absLogHeight =
      (Submodule.span K (Set.range A.row)).absLogHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.absLogHeight_comap_piEquiv_dualAnnihilator]

end Absolute

end Matrix

section Examples

open Matrix Submodule

private lemma mulHeight_one_three : Height.mulHeight ![(1 : ℚ), 3] = 3 := by
  have hx : (![(1 : ℚ), 3]) = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), 3] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |(![(1 : ℤ), 3]) i|) = 3 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num))
    fin_cases i <;> norm_num
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

private lemma mulHeight_zero_one : Height.mulHeight ![(0 : ℚ), 1] = 1 := by
  have hx : (![(0 : ℚ), 1]) = ((↑) : ℤ → ℚ) ∘ ![(0 : ℤ), 1] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |(![(0 : ℤ), 1]) i|) = 1 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num))
    fin_cases i <;> norm_num
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

example :
    (LinearMap.ker (Matrix.of ![![(1 : ℚ), 3]] : Matrix (Fin 1) (Fin 2) ℚ).mulVecLin).mulHeight
      = 3 := by
  rw [Matrix.mulHeight_ker_mulVecLin]
  have hrange : Set.range (Matrix.of ![![(1 : ℚ), 3]] : Matrix (Fin 1) (Fin 2) ℚ).row
      = {![(1 : ℚ), 3]} := Set.range_unique
  have hne : ![(1 : ℚ), 3] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [hrange, Submodule.mulHeight_span_singleton hne, mulHeight_one_three]

example : (span ℚ {![(1 : ℚ), 3]}) ⊔ (span ℚ {![(0 : ℚ), 1]}) = ⊤ ∧
    (span ℚ {![(0 : ℚ), 1]}).mulHeight ≠ (span ℚ {![(1 : ℚ), 3]}).mulHeight := by
  constructor
  · refine Submodule.eq_top_iff'.2 fun x ↦ ?_
    have hx : x = x 0 • ![(1 : ℚ), 3] + (x 1 - 3 * x 0) • ![(0 : ℚ), 1] := by
      funext i
      fin_cases i
      · simp
      · simp
        ring
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · have h0 : ![(0 : ℚ), 1] ≠ 0 := fun h ↦ by simpa using congrFun h 1
    have h1 : ![(1 : ℚ), 3] ≠ 0 := fun h ↦ by simpa using congrFun h 0
    rw [Submodule.mulHeight_span_singleton h0, Submodule.mulHeight_span_singleton h1,
      mulHeight_zero_one, mulHeight_one_three]
    norm_num

example :
    (LinearMap.ker
        (Matrix.of ![![(1 : ℚ), 1, 1]] : Matrix (Fin 1) (Fin 3) ℚ).mulVecLin).arakelovMulHeight
      = Real.sqrt 3 := by
  have hrange : Set.range (Matrix.of ![![(1 : ℚ), 1, 1]] : Matrix (Fin 1) (Fin 3) ℚ).row
      = {![(1 : ℚ), 1, 1]} := Set.range_unique
  have hne : ![(1 : ℚ), 1, 1] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [Matrix.arakelovMulHeight_ker_mulVecLin, hrange,
    Submodule.arakelovMulHeight_span_singleton hne,
    show ![(1 : ℚ), 1, 1] = 1 from by funext i; fin_cases i <;> rfl,
    NumberField.arakelovMulHeight_one, Fintype.card_fin, NumberField.totalWeight_eq_finrank,
    Module.finrank_self, Nat.cast_one, Real.sqrt_eq_rpow]
  norm_num

example : ![(1 : ℂ), Complex.I] ∈
    (Submodule.span ℂ {![(1 : ℂ), Complex.I]}).dualAnnihilator.comap
      (Module.piEquiv (Fin 2) ℂ ℂ).toLinearMap := by
  rw [Submodule.mem_comap_piEquiv_dualAnnihilator]
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
  rw [mul_assoc, Complex.I_mul_I]
  ring

example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (V : Submodule K (ι → K)) {m : Type*} (A : Matrix m ι K) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight ∧
      (LinearMap.ker A.mulVecLin).mulHeight = (span K (Set.range A.row)).mulHeight :=
  ⟨Submodule.mulHeight_comap_piEquiv_dualAnnihilator V, Matrix.mulHeight_ker_mulVecLin A⟩

end Examples
