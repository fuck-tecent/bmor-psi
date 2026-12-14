import Mathlib
open Matrix Finset
namespace Pivot
variable {K : Type} [Field K]
lemma anti (d : K) (k : ℕ) (A : Matrix (Fin k) (Fin k) K)
    (h : ∀ i j, i.val + j.val + 1 ≤ k → A i j = if i.val + j.val + 1 = k then d else 0) :
    A.det = (-1 : K) ^ k.choose 2 * d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [det_succ_row_zero, Fintype.sum_eq_single (Fin.last k)]
    · rw [Fin.succAbove_last, h 0 (Fin.last k) (by simp), ih]
      · simp [Nat.choose_succ_succ, pow_add, pow_succ]
        ring
      · intro i j hij
        simp only [submatrix_apply]
        rw [h _ _ (by simp; omega)]
        simp only [Fin.val_succ, Fin.val_castSucc]
        simp only [show i.val+1+j.val+1 = (i.val+j.val+1)+1 by omega, Nat.succ.injEq]
    · intro j hj
      have hj' : j.val ≠ k := fun he => hj (Fin.ext he)
      rw [h 0 j (by simp; omega), ite_eq_right (by simp; omega)]
      simp

noncomputable def F (S D : ℕ → K) (i j : ℕ) :=
  ∑ a ∈ range (i+1), D a * ∑ b ∈ range (j+1), D b * S (i+j-a-b)

lemma form (S D : ℕ → K) (n k : ℕ) (hk : 1 ≤ k)
    (h : ∀ m : ℕ, m < 2*n →
      (∑ i ∈ range (m+1), D i * S (m-i)) = if m+1 = k then 1 else 0)
    (i j : ℕ) (hij : i+j < 2*n) :
    (i+j+1 ≤ k → F S D i j = if i+j+1 = k then D 0 else 0) ∧
    (k ≤ i → F S D i j = if k ≤ j then -D (i+j+1-k) else 0) := by
  induction j generalizing i with
  | zero =>
    have e : F S D i 0 = D 0 * (if i+1 = k then 1 else 0) := by
      rw [← h i (by omega), F, mul_sum]
      apply sum_congr rfl
      intro a _
      simp [mul_left_comm]
    rw [e]
    split_ifs <;> simp_all; omega
  | succ j ih =>
    have e : F S D i (j+1) = F S D (i+1) j +
        D (j+1) * (if i+1 = k then 1 else 0) - D (i+1) * (if j+1 = k then 1 else 0) := by
      rw [← h i (by omega), ← h j (by omega), F, F, sum_range_succ _ (i+1)]
      simp only [show i+(j+1) = i+1+j by omega, Nat.add_sub_cancel_left]
      rw [add_right_comm (G := K), add_sub_cancel_right, mul_sum (range (i+1)) _ (D (j+1)), ← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      rw [sum_range_succ, mul_add, show i+1+j-a-(j+1) = i-a by omega]
      ring
    rw [e]
    constructor
    · intro ht
      rw [(ih (i+1) (by omega)).1 (by omega), ite_eq_right (show i+1 ≠ k by omega),
        ite_eq_right (show j+1 ≠ k by omega), show i+1+j = i+(j+1) by omega]
      simp
    · intro hi
      rw [(ih (i+1) (by omega)).2 (by omega), ite_eq_right (show i+1 ≠ k by omega),
        show i+1+j = i+(j+1) by omega]
      by_cases hj : j+1 = k
      · rw [ite_eq_left hj, ite_eq_right (show ¬ k ≤ j by omega), ite_eq_left (show k ≤ j+1 by omega),
          show i+(j+1)+1-k = i+1 by omega]
        ring
      · simp only [ite_eq_right hj, mul_zero, add_zero, sub_zero]
        split_ifs <;> first | rfl | omega

lemma row (D f : ℕ → K) {n : ℕ} (i : Fin n) :
    (∑ a : Fin n, (if a.val ≤ i.val then D (i.val-a.val) else 0) * f a.val) =
    ∑ a ∈ range (i.val+1), D a * f (i.val-a) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (if a ≤ i.val then D (i.val-a) else 0) * f a)]
  rw [← sum_subset (range_mono (show i.val+1 ≤ n by omega)) (by
    intro a _ ha
    simp only [mem_range] at ha
    simp [show ¬ a ≤ i.val by omega])]
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro a ha
  simp only [mem_range] at ha
  simp [show i.val-(i.val-a) = a by omega]

lemma transform (S D : ℕ → K) (n : ℕ) :
    D 0 ^ (2*n) * (Matrix.of (fun i j : Fin n => S (i.val+j.val))).det =
    (Matrix.of (fun i j : Fin n => F S D i.val j.val)).det := by
  let U := Matrix.of (fun i j : Fin n => if j.val ≤ i.val then D (i.val-j.val) else 0)
  let A := Matrix.of (fun i j : Fin n => S (i.val+j.val))
  have hu : U.det = D 0 ^ n := by
    rw [det_of_isLowerTriangular]
    · simp [U]
    · intro i j hij
      change i.val < j.val at hij
      exact ite_eq_right (Nat.not_le.mpr hij)
  have he : U * (A * U.transpose) = Matrix.of (fun i j : Fin n => F S D i.val j.val) := by
    ext i j
    simp only [Matrix.mul_apply, U, A, of_apply, transpose_apply]
    rw [row D (fun a => ∑ b : Fin n, S (a+b.val) *
      (if b.val ≤ j.val then D (j.val-b.val) else 0)) i, F]
    apply sum_congr rfl
    intro a ha
    congr 1
    simp_rw [mul_comm (S _)]
    rw [row D (fun b => S (i.val-a+b)) j]
    apply sum_congr rfl
    intro b hb
    simp only [mem_range] at ha hb
    rw [show i.val-a+(j.val-b) = i.val+j.val-a-b by omega]
  rw [← he, det_mul, det_mul, det_transpose, hu, two_mul, pow_add]
  change _ * A.det = _
  ring
end Pivot
open Pivot
theorem Conjectures.Goldbach.Ff17HankelPivot : (by
  classical
  exact
    ∀ (K : Type) [Field K] (n k : ℕ), 1 ≤ k → k ≤ n →
    ∀ S D : ℕ → K,
    (∀ m : ℕ, m < 2*n →
      (∑ i ∈ Finset.range (m+1), D i * S (m-i)) = if m+1 = k then 1 else 0) →
    let B := fun (l : ℕ) (Y : ℕ → K) =>
      Matrix.det (Matrix.of (fun i j : Fin l => Y (i.val+j.val)))
    D 0 ^ (2*n) * B n S =
      (-1 : K) ^ (k.choose 2) * D 0 ^ k * B (n-k) (fun r => -D (k+1+r))) := by

  classical
  intro K inst n k hk hn S D h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp only
  rw [transform, Nat.add_sub_cancel_left]
  let A := Matrix.of (fun i j : Fin k => F S D i.val j.val)
  let B := Matrix.of (fun i : Fin k => fun j : Fin t => F S D i.val (k+j.val))
  let C := Matrix.of (fun i j : Fin t => -D (k+1+(i.val+j.val)))
  let M := Matrix.of (fun i j : Fin (k+t) => F S D i.val j.val)
  let e : Fin k ⊕ Fin t ≃ Fin (k+t) := finSumFinEquiv
  have hm : M.submatrix e e = Matrix.fromBlocks A B 0 C := by
    ext i j
    cases i <;> cases j
    · rfl
    · rfl
    · rename_i i j
      change F S D (k+i.val) j.val = 0
      rw [(form S D _ _ hk h _ _ (by omega)).2 (by omega), ite_eq_right (by omega)]
    · rename_i i j
      change F S D (k+i.val) (k+j.val) = -D (k+1+(i.val+j.val))
      rw [(form S D _ _ hk h _ _ (by omega)).2 (by omega), ite_eq_left (by omega),
        show k+i.val+(k+j.val)+1-k = k+1+(i.val+j.val) by omega]
  rw [← det_submatrix_equiv_self e M, hm, det_fromBlocks_zero₂₁, anti (D 0)]
  · intro i j hij
    exact (form S D _ _ hk h _ _ (by omega)).1 hij
