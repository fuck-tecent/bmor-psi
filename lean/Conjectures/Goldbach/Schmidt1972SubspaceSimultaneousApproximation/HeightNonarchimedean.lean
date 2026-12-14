import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightPlucker
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Fintype.Order
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Basic.Real.Pointwise
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Nonarchimedean
section

namespace exteriorPower

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

private theorem det_submatrix_eq_zero_or_eq_or_eq_neg (X : Fin k → (ι → R)) (f : Fin k → ι) :
    (Matrix.of fun i j ↦ X i (f j)).det = 0 ∨
      ∃ s : Set.powersetCard ι k, (Matrix.of fun i j ↦ X i (f j)).det = plucker k X s ∨
        (Matrix.of fun i j ↦ X i (f j)).det = -plucker k X s := by
  classical
  by_cases hf : Function.Injective f
  · right
    have hcard : (Finset.image f Finset.univ).card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    set s : Set.powersetCard ι k := ⟨Finset.image f Finset.univ, by simpa using hcard⟩ with hs
    have hmem (i : Fin k) : f i ∈ (s : Finset ι) := by simp [hs]
    let e : Fin k ≃ (s : Finset ι) :=
      Equiv.ofBijective (fun i ↦ ⟨f i, hmem i⟩)
        ⟨fun i j hij ↦ hf (congrArg Subtype.val hij), by
          rintro ⟨x, hx⟩
          simp only [hs, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨i, hi⟩ := hx
          exact ⟨i, by simp [hi]⟩⟩
    set σ : Equiv.Perm (Fin k) :=
      e.trans (Set.powersetCard.orderIsoOfFin s).symm.toEquiv with hσ
    refine ⟨s, ?_⟩
    have hcoe (j : Fin k) : Set.powersetCard.ofFinEmbEquiv.symm s j
        = ((Set.powersetCard.orderIsoOfFin s j : (s : Finset ι)) : ι) := rfl
    have hfσ (j : Fin k) : Set.powersetCard.ofFinEmbEquiv.symm s (σ j) = f j := by
      rw [hcoe, hσ]
      simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply, e]
      rfl
    have hsub : (Matrix.of fun i j ↦ X i (f j)) =
        (Matrix.of fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s j)).submatrix id σ := by
      ext i j
      simp [hfσ j]
    rw [hsub, Matrix.det_permute', ← plucker_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  · left
    rw [Function.not_injective_iff] at hf
    obtain ⟨i, j, hfij, hij⟩ := hf
    exact Matrix.det_zero_of_column_eq hij fun l ↦ by simp [hfij]

theorem plucker_mul (g : Matrix (Fin k) (Fin k) R) (X : Fin k → (ι → R)) :
    plucker k (fun i ↦ (g * Matrix.of X) i) = g.det • plucker k X := by
  funext s
  rw [plucker_apply, Pi.smul_apply, smul_eq_mul, plucker_apply, ← Matrix.det_mul]
  congr 1

variable {p q : ℕ}

theorem plucker_append_mul (g : Matrix (Fin p) (Fin p) R) (h : Matrix (Fin q) (Fin q) R)
    (x : Matrix (Fin q) (Fin p) R) (A : Fin p → (ι → R)) (B : Fin q → (ι → R)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i)
        (fun i ↦ (x * Matrix.of A + h * Matrix.of B) i))
      = (g.det * h.det) • plucker (p + q) (Fin.append A B) := by
  classical
  set G : Matrix (Fin (p + q)) (Fin (p + q)) R :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 x h) with hG
  have hdet : G.det = g.det * h.det := by
    rw [hG, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hentry (i : Fin (p + q)) (j : ι) : (G * Matrix.of (Fin.append A B)) i j
      = (∑ a, Matrix.fromBlocks g 0 x h (finSumFinEquiv.symm i) (Sum.inl a) * A a j) +
        ∑ b, Matrix.fromBlocks g 0 x h (finSumFinEquiv.symm i) (Sum.inr b) * B b j := by
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp [hG]
  have hfam : Fin.append (fun i ↦ (g * Matrix.of A) i)
      (fun i ↦ (x * Matrix.of A + h * Matrix.of B) i)
      = fun i ↦ (G * Matrix.of (Fin.append A B)) i := by
    funext i j
    induction i using Fin.addCases with
    | left a => rw [Fin.append_left, hentry]; simp [Matrix.mul_apply]
    | right b =>
        rw [Fin.append_right, hentry]
        simp [Matrix.mul_apply, Matrix.add_apply]
  rw [hfam, plucker_mul, hdet]

variable {K : Type*} [Field K]

theorem apply_det_le_iSup_plucker (v : AbsoluteValue K ℝ) (X : Fin k → (ι → K)) (f : Fin k → ι) :
    v ((Matrix.of fun i j ↦ X i (f j)).det) ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) := by
  have hnn : (0 : ℝ) ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    Real.iSup_nonneg fun s ↦ v.nonneg _
  rcases det_submatrix_eq_zero_or_eq_or_eq_neg X f with h | ⟨s, h | h⟩
  · rw [h]
    simpa using hnn
  · rw [h]
    exact Finite.le_ciSup_of_le s le_rfl
  · rw [h, v.map_neg]
    exact Finite.le_ciSup_of_le s le_rfl

section Nonarchimedean

variable {v : AbsoluteValue K ℝ}

theorem iSup_plucker_nonneg (v : AbsoluteValue K ℝ) (X : Fin k → (ι → K)) :
    0 ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
  Real.iSup_nonneg fun _ ↦ v.nonneg _

private theorem apply_det_le_one (hv : IsNonarchimedean v) {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n K} (hM : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  rw [map_mul]
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, one_mul, map_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ hM _ _

theorem iSup_plucker_le_one (hv : IsNonarchimedean v) {X : Fin k → (ι → K)}
    (hX : ∀ i j, v (X i j) ≤ 1) : (⨆ s : Set.powersetCard ι k, v (plucker k X s)) ≤ 1 := by
  refine Real.iSup_le (fun s ↦ ?_) zero_le_one
  rw [plucker_apply]
  exact apply_det_le_one hv fun i j ↦ hX _ _

theorem exists_integral_basis (v : AbsoluteValue K ℝ) {X : Fin k → (ι → K)}
    (hX : plucker k X ≠ 0) :
    ∃ (g : Matrix (Fin k) (Fin k) K) (s₀ : Set.powersetCard ι k),
      (∀ i j, v ((g * Matrix.of X) i j) ≤ 1) ∧
        (Matrix.of fun i j ↦ (g * Matrix.of X) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1 ∧
          v g.det * (⨆ s : Set.powersetCard ι k, v (plucker k X s)) = 1 := by
  classical
  obtain ⟨s₁, hs₁⟩ := Function.ne_iff.mp hX
  have : Nonempty (Set.powersetCard ι k) := ⟨s₁⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s, v (plucker k X s) = ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    exists_eq_ciSup_of_finite
  set M : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hM
  have hvdet : v M.det = ⨆ s : Set.powersetCard ι k, v (plucker k X s) := by
    rw [hM, ← plucker_apply, hs₀]
  have hpos : 0 < ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    lt_of_lt_of_le (v.pos hs₁) (Finite.le_ciSup_of_le s₁ le_rfl)
  have hne : M.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvdet
    exact hpos.ne' hvdet.symm
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
  refine ⟨M⁻¹, s₀, fun i j ↦ ?_, ?_, ?_⟩
  · have hmv : (M.adjugate * Matrix.of X) i j = (M.adjugate *ᵥ fun l ↦ X l j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h1 : (M⁻¹ * Matrix.of X) i j = M.det⁻¹ * (M.updateCol i fun l ↦ X l j).det := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        hmv, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    have h2 : M.updateCol i (fun l ↦ X l j)
        = Matrix.of fun l m ↦
            X l (Function.update (⇑(Set.powersetCard.ofFinEmbEquiv.symm s₀)) i j m) := by
      ext l m
      rcases eq_or_ne m i with rfl | hm
      · simp
      · simp [hm, hM]
    rw [h1, h2, map_mul, map_inv₀, hvdet, inv_mul_le_iff₀ hpos, mul_one]
    exact apply_det_le_iSup_plucker v X _
  · have h3 : (Matrix.of fun i j ↦
        (M⁻¹ * Matrix.of X) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = M⁻¹ * M := by
      ext i j
      simp [Matrix.mul_apply, hM]
    rw [h3, Matrix.nonsing_inv_mul _ hunit]
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_inv₀, hvdet,
      inv_mul_cancel₀ hpos.ne']

variable {p q r : ℕ}

private theorem plucker_append_eq_zero_left {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hB : plucker q B = 0) : plucker (q + r) (Fin.append B C) = 0 := by
  rw [plucker_eq_zero_iff] at hB ⊢
  exact fun h ↦ hB (by
    simpa [Function.comp_def] using h.comp (Fin.castAdd r) (Fin.castAdd_injective _ _))

private theorem plucker_append_eq_zero_right {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hC : plucker r C = 0) : plucker (q + r) (Fin.append B C) = 0 := by
  rw [plucker_eq_zero_iff] at hC ⊢
  exact fun h ↦ hC (by
    simpa [Function.comp_def] using h.comp (Fin.natAdd q) (Fin.natAdd_injective _ _))

private theorem iSup_plucker_eq_zero {X : Fin k → (ι → K)} (hX : plucker k X = 0) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s)) = 0 := by
  have h : ∀ s : Set.powersetCard ι k, v (plucker k X s) = 0 := by simp [hX]
  exact le_antisymm (Real.iSup_le (fun s ↦ (h s).le) le_rfl) (iSup_plucker_nonneg v X)

omit [Fintype ι] [LinearOrder ι] in
private theorem append_apply_le_one {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hB : ∀ i j, v (B i j) ≤ 1) (hC : ∀ i j, v (C i j) ≤ 1) (i : Fin (q + r)) (j : ι) :
    v (Fin.append B C i j) ≤ 1 := by
  induction i using Fin.addCases with
  | left a => rw [Fin.append_left]; exact hB a j
  | right b => rw [Fin.append_right]; exact hC b j

theorem plucker_append_mul_left_right (g : Matrix (Fin p) (Fin p) K)
    (h : Matrix (Fin q) (Fin q) K) (A : Fin p → (ι → K)) (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i) (fun i ↦ (h * Matrix.of B) i))
      = (g.det * h.det) • plucker (p + q) (Fin.append A B) := by
  simpa using plucker_append_mul g h 0 A B

theorem plucker_append_add (x : Matrix (Fin q) (Fin p) K) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append A (fun i ↦ (x * Matrix.of A + Matrix.of B) i))
      = plucker (p + q) (Fin.append A B) := by
  have key := plucker_append_mul 1 1 x A B
  simp only [Matrix.det_one, one_mul, Matrix.one_mul, one_smul] at key
  exact key

theorem iSup_plucker_append_le (hv : IsNonarchimedean v) (B : Fin q → (ι → K))
    (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B C) s)) ≤
      (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
        (⨆ s : Set.powersetCard ι r, v (plucker r C s)) := by
  rcases eq_or_ne (plucker q B) 0 with hB0 | hB0
  · rw [iSup_plucker_eq_zero (plucker_append_eq_zero_left hB0), iSup_plucker_eq_zero hB0,
      zero_mul]
  rcases eq_or_ne (plucker r C) 0 with hC0 | hC0
  · rw [iSup_plucker_eq_zero (plucker_append_eq_zero_right hC0), iSup_plucker_eq_zero hC0,
      mul_zero]
  obtain ⟨g, -, hgint, -, hgdet⟩ := exists_integral_basis v hB0
  obtain ⟨h, -, hhint, -, hhdet⟩ := exists_integral_basis v hC0
  have hkey : (⨆ s : Set.powersetCard ι (q + r),
      v (plucker (q + r) (Fin.append (fun i ↦ (g * Matrix.of B) i)
        (fun i ↦ (h * Matrix.of C) i)) s)) ≤ 1 :=
    iSup_plucker_le_one hv (append_apply_le_one hgint hhint)
  rw [plucker_append_mul_left_right] at hkey
  have hconst : ∀ s : Set.powersetCard ι (q + r),
      v (((g.det * h.det) • plucker (q + r) (Fin.append B C)) s)
        = (v g.det * v h.det) * v (plucker (q + r) (Fin.append B C) s) := by
    intro s
    simp [smul_eq_mul, map_mul, mul_assoc]
  simp only [hconst] at hkey
  rw [← Real.mul_iSup_of_nonneg (by positivity)] at hkey
  have hab : 0 < v g.det * v h.det := by
    have h1 : v g.det ≠ 0 := left_ne_zero_of_mul_eq_one hgdet
    have h2 : v h.det ≠ 0 := left_ne_zero_of_mul_eq_one hhdet
    exact mul_pos ((v.nonneg _).lt_of_ne' h1) ((v.nonneg _).lt_of_ne' h2)
  refine le_of_mul_le_mul_right ?_ hab
  calc (⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B C) s)) *
        (v g.det * v h.det) ≤ 1 := by rw [mul_comm]; exact hkey
    _ = (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
          (⨆ s : Set.powersetCard ι r, v (plucker r C s)) * (v g.det * v h.det) := by
        rw [show (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
              (⨆ s : Set.powersetCard ι r, v (plucker r C s)) * (v g.det * v h.det)
            = (v g.det * (⨆ s : Set.powersetCard ι q, v (plucker q B s))) *
              (v h.det * (⨆ s : Set.powersetCard ι r, v (plucker r C s))) from by ring,
          hgdet, hhdet, one_mul]

theorem plucker_append_mul_left (g : Matrix (Fin p) (Fin p) K) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i) B)
      = g.det • plucker (p + q) (Fin.append A B) := by
  have key := plucker_append_mul g 1 0 A B
  simp only [Matrix.det_one, mul_one, Matrix.zero_mul, zero_add, Matrix.one_mul] at key
  exact key

private theorem iSup_plucker_of_eq_smul {c : K} {X Y : Fin k → (ι → K)}
    (h : plucker k X = c • plucker k Y) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s))
      = v c * ⨆ s : Set.powersetCard ι k, v (plucker k Y s) := by
  rw [Real.mul_iSup_of_nonneg (v.nonneg c)]
  exact iSup_congr fun s ↦ by rw [h]; simp [smul_eq_mul, map_mul]

private theorem iSup_plucker_le_iSup_plucker_append {A : Fin p → (ι → K)} {B : Fin q → (ι → K)}
    {s₀ : Set.powersetCard ι p}
    (hA : (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1)
    (hB : ∀ i j, B i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0) :
    (⨆ s : Set.powersetCard ι q, v (plucker q B s)) ≤
      ⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s) := by
  have hA' (a b : Fin p) :
      A a (Set.powersetCard.ofFinEmbEquiv.symm s₀ b) = (1 : Matrix (Fin p) (Fin p) K) a b := by
    rw [← hA]
    rfl
  refine Real.iSup_le (fun s ↦ ?_) (iSup_plucker_nonneg v _)
  set f : Fin (p + q) → ι := Fin.append (⇑(Set.powersetCard.ofFinEmbEquiv.symm s₀))
      (⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) with hf
  have hblock : (Matrix.of fun i j ↦ Fin.append A B i (f j))
      = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1
          (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s j)) 0
          (Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s j))) := by
    ext i j
    induction i using Fin.addCases with
    | left a =>
        induction j using Fin.addCases with
        | left b => simp [hf, hA']
        | right b => simp [hf]
    | right a =>
        induction j using Fin.addCases with
        | left b => simp [hf, hB]
        | right b => simp [hf]
  have hdet : (Matrix.of fun i j ↦ Fin.append A B i (f j)).det
      = (Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
    rw [hblock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [plucker_apply, ← hdet]
  exact apply_det_le_iSup_plucker v _ f

omit [Fintype ι] [LinearOrder ι] in

private theorem mul_le_mul_of_normalized {a nA nAB nAC nABC : ℝ} (ha : 0 < a) (hnA : a * nA = 1)
    (hnA' : 0 ≤ nA) (key : a * nABC ≤ a * nAB * (a * nAC)) : nABC * nA ≤ nAB * nAC := by
  have key2 : nABC ≤ a * (nAB * nAC) := by
    refine le_of_mul_le_mul_left ?_ ha
    calc a * nABC ≤ a * nAB * (a * nAC) := key
      _ = a * (a * (nAB * nAC)) := by ring
  calc nABC * nA ≤ a * (nAB * nAC) * nA := mul_le_mul_of_nonneg_right key2 hnA'
    _ = a * nA * (nAB * nAC) := by ring
    _ = nAB * nAC := by rw [hnA, one_mul]

private theorem iSup_plucker_submodular_normalized (hv : IsNonarchimedean v)
    {A : Fin p → (ι → K)} {s₀ : Set.powersetCard ι p}
    (hA : (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1)
    (hAone : (⨆ s : Set.powersetCard ι p, v (plucker p A s)) = 1)
    (B : Fin q → (ι → K)) (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C) s)) := by
  classical
  have hA' (a b : Fin p) :
      A a (Set.powersetCard.ofFinEmbEquiv.symm s₀ b) = (1 : Matrix (Fin p) (Fin p) K) a b := by
    rw [← hA]
    rfl
  have hAmul {m : ℕ} (X : Matrix (Fin m) (Fin p) K) (i : Fin m) (j : Fin p) :
      (X * Matrix.of A) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = X i j := by
    simp [Matrix.mul_apply, hA', Matrix.one_apply]
  set xB : Matrix (Fin q) (Fin p) K :=
    Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hxB
  set xC : Matrix (Fin r) (Fin p) K :=
    Matrix.of fun i j ↦ C i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hxC
  set B' : Fin q → (ι → K) := fun i ↦ ((-xB) * Matrix.of A + Matrix.of B) i with hB'
  set C' : Fin r → (ι → K) := fun i ↦ ((-xC) * Matrix.of A + Matrix.of C) i with hC'
  have hB'0 (i : Fin q) (j : Fin p) :
      B' i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0 := by
    rw [hB']
    simp [Matrix.add_apply, hAmul, hxB]
  have hC'0 (i : Fin r) (j : Fin p) :
      C' i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0 := by
    rw [hC']
    simp [Matrix.add_apply, hAmul, hxC]
  have hpB : plucker (p + q) (Fin.append A B') = plucker (p + q) (Fin.append A B) := by
    rw [hB']
    exact plucker_append_add (-xB) A B
  have hpC : plucker (p + r) (Fin.append A C') = plucker (p + r) (Fin.append A C) := by
    rw [hC']
    exact plucker_append_add (-xC) A C
  have hpBC : plucker (p + (q + r)) (Fin.append A (Fin.append B' C'))
      = plucker (p + (q + r)) (Fin.append A (Fin.append B C)) := by
    have hx : Fin.append B' C' = fun i ↦
        ((-(Matrix.of (Fin.append (fun i ↦ xB i) (fun i ↦ xC i)))) * Matrix.of A
          + Matrix.of (Fin.append B C)) i := by
      funext i j
      induction i using Fin.addCases with
      | left a => simp [hB', Matrix.add_apply, Matrix.mul_apply]
      | right b => simp [hC', Matrix.add_apply, Matrix.mul_apply]
    rw [hx]
    exact plucker_append_add _ A (Fin.append B C)
  calc (⨆ s : Set.powersetCard ι (p + (q + r)),
        v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s))
      = ⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B' C')) s) := by rw [hpBC]
    _ ≤ (⨆ s : Set.powersetCard ι p, v (plucker p A s)) *
          ⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B' C') s) :=
        iSup_plucker_append_le hv A (Fin.append B' C')
    _ = ⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B' C') s) := by
        rw [hAone, one_mul]
    _ ≤ (⨆ s : Set.powersetCard ι q, v (plucker q B' s)) *
          ⨆ s : Set.powersetCard ι r, v (plucker r C' s) := iSup_plucker_append_le hv B' C'
    _ ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B') s)) *
          ⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C') s) :=
        mul_le_mul (iSup_plucker_le_iSup_plucker_append hA hB'0)
          (iSup_plucker_le_iSup_plucker_append hA hC'0) (iSup_plucker_nonneg v C')
          (iSup_plucker_nonneg v _)
    _ = _ := by rw [hpB, hpC]

theorem iSup_plucker_append_append_mul_le (hv : IsNonarchimedean v) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s)) *
        (⨆ s : Set.powersetCard ι p, v (plucker p A s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C) s)) := by
  rcases eq_or_ne (plucker p A) 0 with hA0 | hA0
  · rw [iSup_plucker_eq_zero hA0, mul_zero]
    exact mul_nonneg (iSup_plucker_nonneg v _) (iSup_plucker_nonneg v _)
  obtain ⟨g, s₀, -, hgid, hgdet⟩ := exists_integral_basis v hA0
  have ha : 0 < v g.det := (v.nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one hgdet)
  have hAone : (⨆ s : Set.powersetCard ι p, v (plucker p (fun i ↦ (g * Matrix.of A) i) s)) = 1 := by
    rw [iSup_plucker_of_eq_smul (plucker_mul g A)]
    exact hgdet
  have key := iSup_plucker_submodular_normalized hv hgid hAone B C
  rw [iSup_plucker_of_eq_smul (plucker_append_mul_left g A B),
    iSup_plucker_of_eq_smul (plucker_append_mul_left g A C),
    iSup_plucker_of_eq_smul (plucker_append_mul_left g A (Fin.append B C))] at key
  exact mul_le_mul_of_normalized ha hgdet (iSup_plucker_nonneg v A) key

end Nonarchimedean

end exteriorPower

namespace NumberField.FinitePlace

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {p q r : ℕ}

omit [Fintype ι] [LinearOrder ι] in

theorem isNonarchimedean_val (v : FinitePlace K) : IsNonarchimedean (v.val : K → ℝ) :=
  fun x y ↦ by simpa only [← coe_apply] using v.add_le x y

theorem iSup_plucker_append_mul_le (v : FinitePlace K) (a : Fin p → (ι → K))
    (b : Fin q → (ι → K)) (c : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append a (Fin.append b c)) s)) *
        (⨆ s : Set.powersetCard ι p, v (plucker p a s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append a b) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append a c) s)) := by
  simpa only [← coe_apply] using
    exteriorPower.iSup_plucker_append_append_mul_le (isNonarchimedean_val v) a b c

end NumberField.FinitePlace

end
