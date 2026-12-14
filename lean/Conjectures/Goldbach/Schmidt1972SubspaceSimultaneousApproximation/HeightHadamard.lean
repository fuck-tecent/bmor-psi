import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightCauchyBinet
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Sum.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Hadamard
section

namespace Matrix

open Module exteriorPower

section Submatrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}

theorem plucker_row_submatrix {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ R) (f : ι ↪o κ) (s : Set.powersetCard ι q) :
    plucker q (B.submatrix id f).row s
      = plucker q B.row ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
          simp [Set.powersetCard.card_eq s])⟩ := by
  rw [plucker_apply, plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  congr 1
  funext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.row]
  congr 1
  exact congrFun (Finset.orderEmbOfFin_unique _
    (fun x ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ x))
    (f.strictMono.comp (Finset.orderEmbOfFin _ _).strictMono)) j

end Submatrix

section Monotone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}

theorem det_mul_transpose_self_submatrix_le {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ K) (f : ι ↪o κ) :
    ((B.submatrix id f) * (B.submatrix id f)ᵀ).det ≤ (B * Bᵀ).det := by
  classical
  rw [det_mul_transpose_self_eq_sum_sq, det_mul_transpose_self_eq_sum_sq]
  set F : Set.powersetCard ι q → Set.powersetCard κ q := fun s ↦
    ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
      simp [Set.powersetCard.card_eq s])⟩ with hFdef
  have hF : Function.Injective F := fun s t h ↦
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  calc ∑ s : Set.powersetCard ι q, plucker q (B.submatrix id f).row s ^ 2
      = ∑ s : Set.powersetCard ι q, plucker q B.row (F s) ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_submatrix]
    _ = ∑ t ∈ Finset.image F Finset.univ, plucker q B.row t ^ 2 :=
        (Finset.sum_image (f := fun t ↦ plucker q B.row t ^ 2) fun x _ y _ h ↦ hF h).symm
    _ ≤ ∑ t : Set.powersetCard κ q, plucker q B.row t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

theorem det_mul_transpose_self_le_det_add (V W : Matrix (Fin q) ι K) :
    (V * Vᵀ).det ≤ (V * Vᵀ + W * Wᵀ).det := by
  set B : Matrix (Fin q) (ι ⊕ₗ ι) K := Matrix.of fun i j ↦ Sum.elim (V i) (W i) (ofLex j) with hB
  have h1 : B.submatrix id (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl)
      Sum.Lex.inl_strictMono) = V := rfl
  have h2 : B * Bᵀ = V * Vᵀ + W * Wᵀ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      show (∑ c : ι ⊕ₗ ι, B i c * Bᵀ c j) = ∑ c : ι ⊕ ι, B i (toLex c) * Bᵀ (toLex c) j from
        Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
    rfl
  have h := det_mul_transpose_self_submatrix_le B
    (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl) Sum.Lex.inl_strictMono)
  rwa [h1, h2] at h

end Monotone

section Hadamard

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {p q : ℕ}

theorem det_mul_transpose_self_fromRows_le (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K) :
    ((fromRows A B) * (fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  rcases eq_or_ne (A * Aᵀ).det 0 with hA | hA
  ·
    rw [hA, zero_mul]
    refine le_of_eq ?_
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hA
    have hx : (c ᵥ* A) ᵥ* Aᵀ = 0 := by rw [Matrix.vecMul_vecMul]; exact hc
    have h2 : (c ᵥ* A) ⬝ᵥ (c ᵥ* A) = 0 := by
      nth_rewrite 2 [← Matrix.mulVec_transpose]
      rw [Matrix.dotProduct_mulVec, hx, zero_dotProduct]
    have hcA : c ᵥ* A = 0 := dotProduct_self_eq_zero.1 h2
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨Sum.elim c 0, ?_, ?_⟩
    · exact fun h ↦ hc0 (funext fun i ↦ congrFun h (Sum.inl i))
    · rw [← Matrix.vecMul_vecMul, Matrix.vecMul_fromRows]
      simp [hcA]
  ·
    have hAu : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.2 hA
    set X : Matrix (Fin q) (Fin p) K := B * Aᵀ * (A * Aᵀ)⁻¹ with hX
    set B' : Matrix (Fin q) ι K := B - X * A with hB'
    have hXA : X * (A * Aᵀ) = B * Aᵀ := by
      rw [hX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]
    have hB'A : B' * Aᵀ = 0 := by
      rw [hB', Matrix.sub_mul, Matrix.mul_assoc, hXA, sub_self]
    have hAB' : A * B'ᵀ = 0 := by
      have h := congrArg Matrix.transpose hB'A
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h

    have hUdet : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂]
      simp
    have hUM : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1) * fromRows A B
        = fromRows A B' := by
      rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
        Matrix.one_mul, Matrix.neg_mul, hB']
      congr 1
      abel
    have key : ((fromRows A B') * (fromRows A B')ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
      rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hAB',
        Matrix.det_fromBlocks_zero₁₂]
    have hdetM : ((fromRows A B) * (fromRows A B)ᵀ).det
        = ((fromRows A B') * (fromRows A B')ᵀ).det := by
      rw [← hUM, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ (fromRows A B) _, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, hUdet, one_mul, mul_one]

    have hBeq : B = B' + X * A := by rw [hB']; abel
    have hY1 : B' * (X * A)ᵀ = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hB'A, Matrix.zero_mul]
    have hY2 : (X * A) * B'ᵀ = 0 := by rw [Matrix.mul_assoc, hAB', Matrix.mul_zero]
    have hsplit : B * Bᵀ = B' * B'ᵀ + (X * A) * (X * A)ᵀ := by
      conv_lhs => rw [hBeq]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hY1, hY2]
      abel
    calc ((fromRows A B) * (fromRows A B)ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
          rw [hdetM, key]
      _ ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
          refine mul_le_mul_of_nonneg_left ?_ (det_mul_transpose_self_nonneg A)
          rw [hsplit]
          exact det_mul_transpose_self_le_det_add B' (X * A)

theorem det_mul_transpose_self_le_mul (A : Matrix (Fin (p + q)) ι K) :
    (A * Aᵀ).det
      ≤ ((A.submatrix (Fin.castAdd q) id) * (A.submatrix (Fin.castAdd q) id)ᵀ).det *
          ((A.submatrix (Fin.natAdd p) id) * (A.submatrix (Fin.natAdd p) id)ᵀ).det := by
  have hfr : fromRows (A.submatrix (Fin.castAdd q) id) (A.submatrix (Fin.natAdd p) id)
      = A.submatrix finSumFinEquiv id := by
    ext (i | i) j <;> rfl
  have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
      = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp [Matrix.mul_apply]
  have h := det_mul_transpose_self_fromRows_le (A.submatrix (Fin.castAdd q) id)
    (A.submatrix (Fin.natAdd p) id)
  rwa [hfr, hre, Matrix.det_submatrix_equiv_self] at h

theorem det_mul_transpose_self_le_prod {m : ℕ} (A : Matrix (Fin m) ι K) :
    (A * Aᵀ).det ≤ ∏ i, A.row i ⬝ᵥ A.row i := by
  induction m with
  | zero => simp
  | succ m ih =>
      set A' : Matrix (Fin m) ι K := A.submatrix Fin.castSucc id with hA'
      set a : Matrix (Fin 1) ι K := A.submatrix (fun _ ↦ Fin.last m) id with ha
      have hfr : fromRows A' a = A.submatrix finSumFinEquiv id := by
        ext (i | i) j
        · rfl
        · have hi : i = 0 := Subsingleton.elim _ _
          subst hi
          rfl
      have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
          = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
        ext i j
        simp [Matrix.mul_apply]
      have h1 : (a * aᵀ).det = A.row (Fin.last m) ⬝ᵥ A.row (Fin.last m) := by
        rw [Matrix.det_fin_one]
        rfl
      calc (A * Aᵀ).det = ((fromRows A' a) * (fromRows A' a)ᵀ).det := by
            rw [hfr, hre, Matrix.det_submatrix_equiv_self]
        _ ≤ (A' * A'ᵀ).det * (a * aᵀ).det := det_mul_transpose_self_fromRows_le A' a
        _ ≤ (∏ i : Fin m, A'.row i ⬝ᵥ A'.row i) * (a * aᵀ).det := by
            refine mul_le_mul_of_nonneg_right (ih A') ?_
            rw [h1]
            exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        _ = ∏ i : Fin (m + 1), A.row i ⬝ᵥ A.row i := by
            rw [Fin.prod_univ_castSucc, h1]
            rfl

end Hadamard

section Square

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

theorem abs_det_le_prod_sum_abs (M : Matrix (Fin n) (Fin n) K) :
    |M.det| ≤ ∏ i, ∑ j, |M i j| := by
  have hrow : ∀ i : Fin n, M.row i ⬝ᵥ M.row i ≤ (∑ j, |M i j|) ^ 2 := fun i ↦ by
    have hsum : M.row i ⬝ᵥ M.row i = ∑ j, |M i j| ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, pow_two]; rfl
    rw [hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
  have hsq : |M.det| ^ 2 ≤ (∏ i, ∑ j, |M i j|) ^ 2 := by
    rw [sq_abs, ← Finset.prod_pow]
    calc M.det ^ 2 = (M * Mᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two]
      _ ≤ ∏ i, M.row i ⬝ᵥ M.row i := det_mul_transpose_self_le_prod M
      _ ≤ ∏ i, (∑ j, |M i j|) ^ 2 :=
          Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
            fun i _ ↦ hrow i
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) hsq

end Square

section Complex

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m n : ℕ}

def reGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).re * (B a' j).re + (B a j).im * (B a' j).im)

def imGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).im * (B a' j).re - (B a j).re * (B a' j).im)

def realify (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m ⊕ Fin m) (ι ⊕ₗ ι) ℝ :=
  Matrix.of fun i j ↦
    Sum.elim (fun a ↦ Sum.elim (fun b ↦ (B a b).re) (fun b ↦ (B a b).im) (ofLex j))
      (fun a ↦ Sum.elim (fun b ↦ -(B a b).im) (fun b ↦ (B a b).re) (ofLex j)) i

omit [LinearOrder ι] in

private theorem sum_lex_mul (f g f' g' : ι → ℝ) :
    (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = (∑ b, f b * f' b) + ∑ b, g b * g' b := by
  rw [show (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = ∑ c : ι ⊕ ι, Sum.elim f g c * Sum.elim f' g' c from
    Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
  simp

omit [LinearOrder ι] in

theorem realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    realify B * (realify B)ᵀ =
      Matrix.fromBlocks (reGram B) (imGram B) (-(imGram B)) (reGram B) := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [realify, Matrix.of_apply, Matrix.transpose_apply]
  cases i with
  | inl a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₁₁]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
    | inr a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₁₂]
        simp only [imGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  | inr a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₂₁]
        simp only [imGram, Matrix.neg_apply, Matrix.of_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    | inr a' =>
        simp only [Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₂₂]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [LinearOrder ι] in
private theorem mul_conj_eq (z w : ℂ) :
    z * (starRingEnd ℂ) w
      = ((z.re * w.re + z.im * w.im : ℝ) : ℂ)
        + Complex.I * ((z.im * w.re - z.re * w.im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

omit [LinearOrder ι] in

theorem gram_eq_reGram_add (B : Matrix (Fin m) ι ℂ) :
    B * Bᴴ = (reGram B).map (↑) + Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_conj_eq _ _

omit [LinearOrder ι] in

theorem gram_transpose_eq_reGram_sub (B : Matrix (Fin m) ι ℂ) :
    (B * Bᴴ)ᵀ = (reGram B).map (↑) - Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Bᴴ j a = (starRingEnd ℂ) (B a j) from rfl, mul_conj_eq]
  push_cast
  ring

theorem det_fromBlocks_neg_comm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks X Y (-Y) X).det
      = (X - Complex.I • Y).det * (X + Complex.I • Y).det := by
  set L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 1 with hLdef
  set R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) 0 1 with hRdef
  have hL : L.det = 1 := by rw [hLdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hR : R.det = 1 := by rw [hRdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hmul : L * Matrix.fromBlocks X Y (-Y) X * R
      = Matrix.fromBlocks (X - Complex.I • Y) 0 (-Y) (X + Complex.I • Y) := by
    rw [hLdef, hRdef, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [smul_smul, Complex.I_mul_I] <;> module
  have h := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₁₂] at h
  exact h

omit [LinearOrder ι] in
private theorem map_fromBlocks_cast (P Q : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.fromBlocks P Q (-Q) P).map ((↑) : ℝ → ℂ)
      = Matrix.fromBlocks (P.map (↑)) (Q.map (↑)) (-(Q.map (↑))) (P.map (↑)) := by
  ext i j
  cases i <;> cases j <;> simp

omit [LinearOrder ι] in

theorem det_realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    (((realify B * (realify B)ᵀ).det : ℝ) : ℂ) = (B * Bᴴ).det ^ 2 := by
  rw [show (((realify B * (realify B)ᵀ).det : ℝ) : ℂ)
      = ((realify B * (realify B)ᵀ).map ((↑) : ℝ → ℂ)).det from
    Complex.ofRealHom.map_det _, realify_mul_transpose, map_fromBlocks_cast,
    det_fromBlocks_neg_comm, ← gram_transpose_eq_reGram_sub, ← gram_eq_reGram_add,
    Matrix.det_transpose, sq]

omit [LinearOrder ι] in
private theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]

omit [LinearOrder ι] in

theorem row_dotProduct_realify (B : Matrix (Fin m) ι ℂ) (i : Fin m ⊕ Fin m) :
    (realify B).row i ⬝ᵥ (realify B).row i = ∑ j, ‖B (Sum.elim id id i) j‖ ^ 2 := by
  cases i with
  | inl a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inl, id_eq]
      rw [sum_lex_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (norm_sq_eq _).symm
  | inr a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inr, id_eq]
      rw [sum_lex_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sq_eq]
      ring

theorem sum_sq_norm_plucker_row_le_prod (B : Matrix (Fin m) ι ℂ) :
    ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 ≤ ∏ i, ∑ j, ‖B i j‖ ^ 2 := by
  set S : ℝ := ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 with hS
  set T : ℝ := ∏ i, ∑ j, ‖B i j‖ ^ 2 with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ by positivity
  have hT0 : 0 ≤ T := Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  set D : Matrix (Fin (m + m)) (ι ⊕ₗ ι) ℝ :=
    (realify B).submatrix ⇑finSumFinEquiv.symm id with hD
  have hDD : D * Dᵀ = (realify B * (realify B)ᵀ).submatrix
      ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm := by
    ext i k
    simp [hD, Matrix.mul_apply]
  have hdet : (D * Dᵀ).det = S ^ 2 := by
    have h := det_realify_mul_transpose B
    rw [Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm] at h
    rw [hDD, Matrix.det_submatrix_equiv_self, hS]
    exact Complex.ofReal_inj.mp (by push_cast at h ⊢; exact h)
  have hprod : ∏ i, D.row i ⬝ᵥ D.row i = T ^ 2 := by
    rw [show (∏ i, D.row i ⬝ᵥ D.row i)
        = ∏ i : Fin m ⊕ Fin m, (realify B).row i ⬝ᵥ (realify B).row i from
      Fintype.prod_equiv finSumFinEquiv.symm _ _ fun i ↦ rfl, Fintype.prod_sum_type]
    simp only [row_dotProduct_realify, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [hT, sq]
  have hle : S ^ 2 ≤ T ^ 2 := by
    rw [← hdet, ← hprod]
    exact Matrix.det_mul_transpose_self_le_prod D
  nlinarith [hle, hS0, hT0]

end Complex

end Matrix

section Examples

open Matrix exteriorPower

example : ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ) *
      (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ).det
    ≤ ∏ i, (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i ⬝ᵥ
        (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i :=
  Matrix.det_mul_transpose_self_le_prod _

example : ((Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℚ) *
      (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ).det = 1 ∧
    ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ) *
      (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ).det ≠
    ∏ i, (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i ⬝ᵥ
        (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i := by
  constructor
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Fin.prod_univ_succ]

example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {p q m : ℕ} (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K)
    (C : Matrix (Fin m) ι K) :
    ((Matrix.fromRows A B) * (Matrix.fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det ∧
      (C * Cᵀ).det ≤ ∏ i, C.row i ⬝ᵥ C.row i :=
  ⟨Matrix.det_mul_transpose_self_fromRows_le A B, Matrix.det_mul_transpose_self_le_prod C⟩

end Examples

end
