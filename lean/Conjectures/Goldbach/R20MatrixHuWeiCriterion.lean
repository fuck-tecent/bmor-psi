import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace Conjectures.Goldbach.R20MatrixHuWeiCriterionAux

private def matGcd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)

private lemma matGcd_dvd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    matGcd A ∣ A i j :=
  Finset.gcd_dvd (Finset.mem_univ (i, j))

private lemma dvd_matGcd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (h : ∀ i j, d ∣ A i j) : d ∣ matGcd A :=
  Finset.dvd_gcd (fun x _ => h x.1 x.2)

private lemma dvd_prod_sub_prod {α : Type*} [DecidableEq α] (s : Finset α)
    (f h : α → ℤ) (g : ℤ) (hf : ∀ x ∈ s, g ∣ f x - h x) :
    g ∣ (∏ x ∈ s, f x) - (∏ x ∈ s, h x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : g ∣ f a - h a := hf a (Finset.mem_insert_self a s)
    have h2 : g ∣ (∏ x ∈ s, f x) - (∏ x ∈ s, h x) :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hEq : f a * (∏ x ∈ s, f x) - h a * (∏ x ∈ s, h x) =
        (f a - h a) * (∏ x ∈ s, f x) + h a * ((∏ x ∈ s, f x) - (∏ x ∈ s, h x)) := by
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma necessary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p q : ℤ)
    (h : ∃ X Y : Matrix (Fin n) (Fin n) ℤ, X + Y = A ∧ X.det = p ∧ Y.det = q) :
    matGcd A ∣ p - (-1) ^ n * q := by
  rcases h with ⟨X, Y, hXY, hXdet, hYdet⟩
  have hX : X = A - Y := eq_sub_of_add_eq hXY
  subst hXdet hYdet
  have hneg : (-Y).det = (-1 : ℤ) ^ n * Y.det := by
    rw [Matrix.det_neg, Fintype.card_fin]
  rw [← hneg, hX, Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun σ _ => ?_)
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  refine dvd_prod_sub_prod Finset.univ (fun i => (A - Y) (σ i) i) (fun i => (-Y) (σ i) i)
    (matGcd A) (fun i _ => ?_)
  have hsub : (A - Y) (σ i) i - (-Y) (σ i) i = A (σ i) i := by
    simp [Matrix.sub_apply, Matrix.neg_apply]
  rw [hsub]
  exact matGcd_dvd A (σ i) i

private def HasDecomp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p q : ℤ) : Prop :=
  ∃ X Y : Matrix (Fin n) (Fin n) ℤ, X + Y = A ∧ X.det = p ∧ Y.det = q

private def Solvable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ p q : ℤ, matGcd A ∣ p - (-1) ^ n * q → HasDecomp A p q

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private lemma solvable_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : Solvable A.transpose) : Solvable A := by
  intro p q hdiv
  have hdiv' : matGcd A.transpose ∣ p - (-1) ^ n * q := by
    refine dvd_trans ?_ hdiv
    refine dvd_matGcd (fun i j => ?_)
    exact matGcd_dvd A.transpose j i
  rcases h p q hdiv' with ⟨X, Y, hXY, hX, hY⟩
  refine ⟨X.transpose, Y.transpose, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_add, hXY, Matrix.transpose_transpose]
  · rw [Matrix.det_transpose, hX]
  · rw [Matrix.det_transpose, hY]

private lemma solvable_rowPerm {n : ℕ} (e : Equiv.Perm (Fin n)) {A : Matrix (Fin n) (Fin n) ℤ}
    (h : Solvable (A.submatrix e id)) : Solvable A := by
  intro p q hdiv
  set s : ℤ := (Equiv.Perm.sign e.symm : ℤ)
  have hs2 : s * s = 1 := by
    dsimp [s]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e.symm) with h1 | h1 <;> simp [h1]
  have hgcd : matGcd (A.submatrix e id) ∣ matGcd A := by
    refine dvd_matGcd (fun i j => ?_)
    have h1 := matGcd_dvd (A.submatrix e id) (e.symm i) j
    simpa [Matrix.submatrix_apply] using h1
  have hdiv' : matGcd (A.submatrix e id) ∣ s * p - (-1) ^ n * (s * q) := by
    have hEq : s * p - (-1) ^ n * (s * q) = s * (p - (-1) ^ n * q) := by ring
    rw [hEq]
    exact dvd_mul_of_dvd_right (dvd_trans hgcd hdiv) s
  rcases h (s * p) (s * q) hdiv' with ⟨X, Y, hXY, hX, hY⟩
  refine ⟨X.submatrix e.symm id, Y.submatrix e.symm id, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun hXY (e.symm i)) j
    simpa [Matrix.add_apply, Matrix.submatrix_apply] using hij
  · rw [Matrix.det_permute, hX]
    calc s * (s * p) = (s * s) * p := by ring
      _ = p := by rw [hs2, one_mul]
  · rw [Matrix.det_permute, hY]
    calc s * (s * q) = (s * s) * q := by ring
      _ = q := by rw [hs2, one_mul]

private lemma solvable_colPerm {n : ℕ} (e : Equiv.Perm (Fin n)) {A : Matrix (Fin n) (Fin n) ℤ}
    (h : Solvable (A.submatrix id e)) : Solvable A := by
  refine solvable_transpose (solvable_rowPerm e ?_)
  have hEq : A.transpose.submatrix e id = (A.submatrix id e).transpose := by
    ext i j
    rfl
  rw [hEq]
  exact solvable_transpose (by simpa [Matrix.transpose_transpose] using h)

private def rowAdd {n : ℕ} (i j : Fin n) (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.updateRow A i (A i + c • A j)

private lemma rowAdd_apply {n : ℕ} (i j : Fin n) (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (r s : Fin n) :
    rowAdd i j c A r s = if r = i then A i s + c * A j s else A r s := by
  unfold rowAdd
  by_cases hr : r = i
  · subst hr
    simp [Matrix.updateRow_self]
  · simp [hr]

private lemma rowAdd_cancel {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    rowAdd i j (-c) (rowAdd i j c A) = A := by
  ext r s
  simp only [rowAdd_apply]
  by_cases hr : r = i
  · subst hr
    simp [hij.symm]
  · simp [hr]

private lemma rowAdd_add {n : ℕ} (i j : Fin n) (c : ℤ)
    (X Y : Matrix (Fin n) (Fin n) ℤ) :
    rowAdd i j c (X + Y) = rowAdd i j c X + rowAdd i j c Y := by
  ext r s
  simp only [Matrix.add_apply, rowAdd_apply]
  split_ifs <;> ring

private lemma det_rowAdd {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ)
    (X : Matrix (Fin n) (Fin n) ℤ) :
    (rowAdd i j c X).det = X.det := by
  unfold rowAdd
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hzero : (Matrix.updateRow X i (X j)).det = 0 := by
    refine Matrix.det_zero_of_row_eq hij ?_
    simp [Matrix.updateRow_self, Matrix.updateRow_ne hij.symm]
  rw [hzero, mul_zero, add_zero]

private lemma solvable_rowAdd {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ)
    {A : Matrix (Fin n) (Fin n) ℤ} (h : Solvable (rowAdd i j c A)) : Solvable A := by
  intro p q hdiv
  have hgcd : matGcd (rowAdd i j c A) ∣ matGcd A := by
    refine dvd_matGcd (fun r s => ?_)
    have hEq := congrFun (congrFun (rowAdd_cancel hij c A) r) s
    rw [← hEq, rowAdd_apply]
    split_ifs
    · exact dvd_add (matGcd_dvd _ i s) (dvd_mul_of_dvd_right (matGcd_dvd _ j s) (-c))
    · exact matGcd_dvd _ r s
  rcases h p q (dvd_trans hgcd hdiv) with ⟨X, Y, hXY, hX, hY⟩
  refine ⟨rowAdd i j (-c) X, rowAdd i j (-c) Y, ?_, ?_, ?_⟩
  · rw [← rowAdd_add, hXY, rowAdd_cancel hij c A]
  · rw [det_rowAdd hij (-c) X, hX]
  · rw [det_rowAdd hij (-c) Y, hY]

private def colAdd {n : ℕ} (i j : Fin n) (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  (rowAdd i j c A.transpose).transpose

private lemma colAdd_apply {n : ℕ} (i j : Fin n) (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (r s : Fin n) :
    colAdd i j c A r s = if s = i then A r i + c * A r j else A r s := by
  unfold colAdd
  simp only [Matrix.transpose_apply, rowAdd_apply]

private lemma solvable_colAdd {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ)
    {A : Matrix (Fin n) (Fin n) ℤ} (h : Solvable (colAdd i j c A)) : Solvable A := by
  refine solvable_transpose (solvable_rowAdd hij c ?_)
  exact solvable_transpose (by simpa [colAdd, Matrix.transpose_transpose] using h)

private lemma natAbs_emod_lt {a b : ℤ} (hb : b ≠ 0) : (Int.emod a b).natAbs < b.natAbs := by
  have hnonneg : 0 ≤ Int.emod a b := Int.emod_nonneg a hb
  have hlt : Int.emod a b < (b.natAbs : ℤ) := Int.emod_lt a hb
  have h1 : ((Int.emod a b).natAbs : ℤ) = Int.emod a b := Int.natAbs_of_nonneg hnonneg
  omega

private lemma add_neg_ediv_mul_eq_emod (a b : ℤ) :
    a + (-Int.ediv a b) * b = Int.emod a b := by
  have h : Int.emod a b + b * Int.ediv a b = a := Int.emod_add_mul_ediv a b
  linarith

private lemma solvable_clearRowZero_aux {n : ℕ} (hn : 0 < n) :
    ∀ (s : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ j : Fin n, j ≠ ⟨0, hn⟩ → A ⟨0, hn⟩ ⟨0, hn⟩ ∣ A ⟨0, hn⟩ j) →
      (∀ j : Fin n, j ≠ ⟨0, hn⟩ → j ∉ s → A ⟨0, hn⟩ j = 0) →
      (∀ B : Matrix (Fin n) (Fin n) ℤ,
        B ⟨0, hn⟩ ⟨0, hn⟩ = A ⟨0, hn⟩ ⟨0, hn⟩ →
        (∀ i : Fin n, B i ⟨0, hn⟩ = A i ⟨0, hn⟩) →
        (∀ j : Fin n, j ≠ ⟨0, hn⟩ → B ⟨0, hn⟩ j = 0) →
        Solvable B) →
      Solvable A := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A _ hzero hcont
    exact hcont A rfl (fun _ => rfl) (fun j hj => hzero j hj (Finset.notMem_empty j))
  | @insert j s hjs ih =>
    intro A hdiv hzero hcont
    by_cases hj0 : j = ⟨0, hn⟩
    · apply ih A hdiv
      · intro k hk hks
        apply hzero k hk
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hk hj0
        · exact hks hmem'
      · exact hcont
    · set c : ℤ := -Int.ediv (A ⟨0, hn⟩ j) (A ⟨0, hn⟩ ⟨0, hn⟩)
      apply solvable_colAdd hj0 c
      set A' := colAdd j ⟨0, hn⟩ c A
      have hcol0 : ∀ i : Fin n, A' i ⟨0, hn⟩ = A i ⟨0, hn⟩ := by
        intro i
        simp [A', colAdd_apply, Ne.symm hj0]
      have h00 : A' ⟨0, hn⟩ ⟨0, hn⟩ = A ⟨0, hn⟩ ⟨0, hn⟩ := hcol0 ⟨0, hn⟩
      have hjzero : A' ⟨0, hn⟩ j = 0 := by
        simp only [A', colAdd_apply, ite_true, c]
        rw [add_neg_ediv_mul_eq_emod]
        exact Int.emod_eq_zero_of_dvd (hdiv j hj0)
      apply ih A'
      · intro k hk
        rw [h00]
        by_cases hkj : k = j
        · subst hkj; rw [hjzero]; exact dvd_zero _
        · simp only [A', colAdd_apply, hkj, ite_false]; exact hdiv k hk
      · intro k hk hks
        by_cases hkj : k = j
        · subst hkj; exact hjzero
        · simp only [A', colAdd_apply, hkj, ite_false]
          apply hzero k hk
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact hkj rfl
          · exact hks hmem'
      · intro B hB00 hBcol hBzero
        exact hcont B (hB00.trans h00) (fun i => (hBcol i).trans (hcol0 i)) hBzero

private lemma solvable_clearColZero_aux {n : ℕ} (hn : 0 < n) :
    ∀ (s : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → A ⟨0, hn⟩ ⟨0, hn⟩ ∣ A i ⟨0, hn⟩) →
      (∀ j : Fin n, j ≠ ⟨0, hn⟩ → A ⟨0, hn⟩ j = 0) →
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → i ∉ s → A i ⟨0, hn⟩ = 0) →
      (∀ B : Matrix (Fin n) (Fin n) ℤ,
        B ⟨0, hn⟩ ⟨0, hn⟩ = A ⟨0, hn⟩ ⟨0, hn⟩ →
        (∀ j : Fin n, j ≠ ⟨0, hn⟩ → B ⟨0, hn⟩ j = 0) →
        (∀ i : Fin n, i ≠ ⟨0, hn⟩ → B i ⟨0, hn⟩ = 0) →
        Solvable B) →
      Solvable A := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A _ hrow0 hzero hcont
    exact hcont A rfl hrow0 (fun i hi => hzero i hi (Finset.notMem_empty i))
  | @insert i s his ih =>
    intro A hdiv hrow0 hzero hcont
    by_cases hi0 : i = ⟨0, hn⟩
    · apply ih A hdiv hrow0
      · intro k hk hks
        apply hzero k hk
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hk hi0
        · exact hks hmem'
      · exact hcont
    · set c : ℤ := -Int.ediv (A i ⟨0, hn⟩) (A ⟨0, hn⟩ ⟨0, hn⟩)
      apply solvable_rowAdd hi0 c
      set A' := rowAdd i ⟨0, hn⟩ c A
      have hrow0' : ∀ j : Fin n, A' ⟨0, hn⟩ j = A ⟨0, hn⟩ j := by
        intro j
        simp [A', rowAdd_apply, Ne.symm hi0]
      have h00 : A' ⟨0, hn⟩ ⟨0, hn⟩ = A ⟨0, hn⟩ ⟨0, hn⟩ := hrow0' ⟨0, hn⟩
      have hizero : A' i ⟨0, hn⟩ = 0 := by
        simp only [A', rowAdd_apply, ite_true, c]
        rw [add_neg_ediv_mul_eq_emod]
        exact Int.emod_eq_zero_of_dvd (hdiv i hi0)
      apply ih A'
      · intro k hk
        rw [h00]
        by_cases hki : k = i
        · subst hki; rw [hizero]; exact dvd_zero _
        · simp only [A', rowAdd_apply, hki, ite_false]; exact hdiv k hk
      · intro j hj
        rw [hrow0' j]
        exact hrow0 j hj
      · intro k hk hks
        by_cases hki : k = i
        · subst hki; exact hizero
        · simp only [A', rowAdd_apply, hki, ite_false]
          apply hzero k hk
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact hki rfl
          · exact hks hmem'
      · intro B hB00 hBrow hBcol
        exact hcont B (hB00.trans h00) hBrow hBcol

private lemma solvable_reduce_stepA {n : ℕ} (hn : 0 < n)
    (hcont : ∀ A' : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A' ⟨0, hn⟩ ⟨0, hn⟩ ∣ A' i j) →
      (∀ j : Fin n, j ≠ ⟨0, hn⟩ → A' ⟨0, hn⟩ j = 0) →
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → A' i ⟨0, hn⟩ = 0) →
      Solvable A') :
    ∀ m : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∃ i j : Fin n, A i j ≠ 0 ∧ (A i j).natAbs ≤ m) → Solvable A := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A ⟨i0, j0, hne, hle⟩
    let z : Fin n := ⟨0, hn⟩
    apply solvable_rowPerm (Equiv.swap z i0)
    apply solvable_colPerm (Equiv.swap z j0)
    set B := (A.submatrix (Equiv.swap z i0) id).submatrix id (Equiv.swap z j0)
    have hB00 : B z z = A i0 j0 := by
      simp [B, Matrix.submatrix_apply]
    have hB00_ne : B z z ≠ 0 := by rw [hB00]; exact hne
    have hB00_le : (B z z).natAbs ≤ m := by rw [hB00]; exact hle
    by_cases hrow : ∃ j : Fin n, j ≠ z ∧ ¬ (B z z ∣ B z j)
    · rcases hrow with ⟨j, hjz, hndiv⟩
      set c : ℤ := -Int.ediv (B z j) (B z z)
      apply solvable_colAdd hjz c
      set B1 := colAdd j z c B
      have hval : B1 z j = Int.emod (B z j) (B z z) := by
        simp only [B1, colAdd_apply, ite_true, c]
        exact add_neg_ediv_mul_eq_emod (B z j) (B z z)
      have hne1 : B1 z j ≠ 0 := by
        rw [hval]
        intro h0
        exact hndiv (Int.dvd_of_emod_eq_zero h0)
      have hlt1 : (B1 z j).natAbs < m := by
        rw [hval]
        exact lt_of_lt_of_le (natAbs_emod_lt hB00_ne) hB00_le
      exact ih (B1 z j).natAbs hlt1 B1 ⟨z, j, hne1, le_rfl⟩
    · push Not at hrow
      by_cases hcol : ∃ i : Fin n, i ≠ z ∧ ¬ (B z z ∣ B i z)
      · rcases hcol with ⟨i, hiz, hndiv⟩
        set c : ℤ := -Int.ediv (B i z) (B z z)
        apply solvable_rowAdd hiz c
        set B1 := rowAdd i z c B
        have hval : B1 i z = Int.emod (B i z) (B z z) := by
          simp only [B1, rowAdd_apply, ite_true, c]
          exact add_neg_ediv_mul_eq_emod (B i z) (B z z)
        have hne1 : B1 i z ≠ 0 := by
          rw [hval]
          intro h0
          exact hndiv (Int.dvd_of_emod_eq_zero h0)
        have hlt1 : (B1 i z).natAbs < m := by
          rw [hval]
          exact lt_of_lt_of_le (natAbs_emod_lt hB00_ne) hB00_le
        exact ih (B1 i z).natAbs hlt1 B1 ⟨i, z, hne1, le_rfl⟩
      · push Not at hcol
        apply solvable_clearRowZero_aux hn Finset.univ B hrow
          (fun j _ h => (h (Finset.mem_univ j)).elim)
        intro C hC00 hCcol hCrow
        have hCcolDiv : ∀ i : Fin n, i ≠ z → C z z ∣ C i z := by
          intro i hi
          rw [hC00, hCcol i]
          exact hcol i hi
        apply solvable_clearColZero_aux hn Finset.univ C hCcolDiv hCrow
          (fun i _ h => (h (Finset.mem_univ i)).elim)
        intro D hD00 hDrow hDcol
        have hD00_eq : D z z = B z z := hD00.trans hC00
        by_cases hall : ∀ i j : Fin n, D z z ∣ D i j
        · exact hcont D hall hDrow hDcol
        · push Not at hall
          rcases hall with ⟨i, j, hndiv⟩
          have hiz : i ≠ z := by
            intro hi
            subst hi
            by_cases hjz : j = z
            · subst hjz; exact hndiv (dvd_refl _)
            · rw [hDrow j hjz] at hndiv; exact hndiv (dvd_zero _)
          have hjz : j ≠ z := by
            intro hj
            subst hj
            rw [hDcol i hiz] at hndiv
            exact hndiv (dvd_zero _)
          apply solvable_rowAdd (Ne.symm hiz) 1
          set D1 := rowAdd z i 1 D
          have hD1_00 : D1 z z = B z z := by
            have hiz0 : D i z = 0 := hDcol i hiz
            simp only [D1, rowAdd_apply, ite_true, hiz0, mul_zero, add_zero, hD00_eq]
          have hD1_0j : D1 z j = D i j := by
            have hjz0 : D z j = 0 := hDrow j hjz
            simp only [D1, rowAdd_apply, ite_true, hjz0, zero_add, one_mul]
          set c : ℤ := -Int.ediv (D i j) (B z z)
          apply solvable_colAdd hjz c
          set D2 := colAdd j z c D1
          have hval : D2 z j = Int.emod (D i j) (B z z) := by
            simp only [D2, colAdd_apply, ite_true, hD1_0j, hD1_00, c]
            exact add_neg_ediv_mul_eq_emod (D i j) (B z z)
          have hne2 : D2 z j ≠ 0 := by
            rw [hval]
            intro h0
            rw [hD00_eq] at hndiv
            exact hndiv (Int.dvd_of_emod_eq_zero h0)
          have hlt2 : (D2 z j).natAbs < m := by
            rw [hval]
            exact lt_of_lt_of_le (natAbs_emod_lt hB00_ne) hB00_le
          exact ih (D2 z j).natAbs hlt2 D2 ⟨z, j, hne2, le_rfl⟩

private lemma solvable_clearRowR_aux {n : ℕ} (hn : 0 < n) (r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) :
    ∀ (s : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, A ⟨0, hn⟩ ⟨0, hn⟩ ∣ A i j) →
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → A i ⟨0, hn⟩ = 0) →
      (∀ i j : Fin n, i.val < r → i.val < j.val → A i j = 0) →
      (∀ j : Fin n, r < j.val → A ⟨r, hrn⟩ ⟨r, hrn⟩ ∣ A ⟨r, hrn⟩ j) →
      (∀ j : Fin n, r < j.val → j ∉ s → A ⟨r, hrn⟩ j = 0) →
      (∀ B : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, B ⟨0, hn⟩ ⟨0, hn⟩ ∣ B i j) →
        (∀ i : Fin n, i ≠ ⟨0, hn⟩ → B i ⟨0, hn⟩ = 0) →
        (∀ i j : Fin n, i.val < r + 1 → i.val < j.val → B i j = 0) →
        Solvable B) →
      Solvable A := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A hdiv hcol0 hprev _ hzero hcont
    refine hcont A hdiv hcol0 (fun i j hir hij => ?_)
    by_cases hlt : i.val < r
    · exact hprev i j hlt hij
    · have hi : i = ⟨r, hrn⟩ := Fin.ext (by change i.val = r; omega)
      subst hi
      have hrj : r < j.val := hij
      exact hzero j hrj (Finset.notMem_empty j)
  | @insert j s hjs ih =>
    intro A hdiv hcol0 hprev hdivR hzero hcont
    let r0 : Fin n := ⟨r, hrn⟩
    let z : Fin n := ⟨0, hn⟩
    by_cases hjr : r < j.val
    · have hjne : j ≠ r0 := fun h => by subst h; simp [r0] at hjr
      have hjne0 : j ≠ z := fun h => by
        have := congrArg Fin.val h
        simp [z] at this
        omega
      set c : ℤ := -Int.ediv (A r0 j) (A r0 r0)
      apply solvable_colAdd hjne c
      set A' := colAdd j r0 c A
      have hcol0' : ∀ i : Fin n, A' i z = A i z := by
        intro i
        simp [A', colAdd_apply, Ne.symm hjne0]
      have h00' : A' z z = A z z := hcol0' z
      have hdiv' : ∀ i k, A' z z ∣ A' i k := by
        intro i k
        rw [h00']
        simp only [A', colAdd_apply]
        split_ifs
        · exact dvd_add (hdiv i j) (dvd_mul_of_dvd_right (hdiv i r0) c)
        · exact hdiv i k
      have hcol0_zero' : ∀ i : Fin n, i ≠ z → A' i z = 0 := by
        intro i hi
        rw [hcol0' i]
        exact hcol0 i hi
      have hprev' : ∀ i k : Fin n, i.val < r → i.val < k.val → A' i k = 0 := by
        intro i k hir hik
        simp only [A', colAdd_apply]
        split_ifs with hkj
        · have h1 : A i j = 0 := hprev i j hir (by omega)
          have h2 : A i r0 = 0 := hprev i r0 hir hir
          rw [h1, h2, mul_zero, add_zero]
        · exact hprev i k hir hik
      have hA'r0 : A' r0 r0 = A r0 r0 := by
        simp [A', colAdd_apply, Ne.symm hjne]
      have hA'j : A' r0 j = 0 := by
        simp only [A', colAdd_apply, ite_true, c]
        rw [add_neg_ediv_mul_eq_emod]
        exact Int.emod_eq_zero_of_dvd (hdivR j hjr)
      apply ih A' hdiv' hcol0_zero' hprev'
      · intro k hk
        rw [hA'r0]
        by_cases hkj : k = j
        · subst hkj; rw [hA'j]; exact dvd_zero _
        · simp only [A', colAdd_apply, hkj, ite_false]; exact hdivR k hk
      · intro k hk hks
        by_cases hkj : k = j
        · subst hkj; exact hA'j
        · simp only [A', colAdd_apply, hkj, ite_false]
          apply hzero k hk
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact hkj rfl
          · exact hks hmem'
      · exact hcont
    · apply ih A hdiv hcol0 hprev hdivR
      · intro k hk hks
        apply hzero k hk
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hjr hk
        · exact hks hmem'
      · exact hcont

private lemma solvable_clearRowR_wf {n : ℕ} (hn : 0 < n) (r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n)
    (hcont : ∀ B : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, B ⟨0, hn⟩ ⟨0, hn⟩ ∣ B i j) →
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → B i ⟨0, hn⟩ = 0) →
      (∀ i j : Fin n, i.val < r + 1 → i.val < j.val → B i j = 0) →
      Solvable B) :
    ∀ m : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A ⟨0, hn⟩ ⟨0, hn⟩ ∣ A i j) →
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → A i ⟨0, hn⟩ = 0) →
      (∀ i j : Fin n, i.val < r → i.val < j.val → A i j = 0) →
      (∃ j : Fin n, r ≤ j.val ∧ A ⟨r, hrn⟩ j ≠ 0 ∧ (A ⟨r, hrn⟩ j).natAbs ≤ m) →
      Solvable A := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A hdiv hcol0 hprev ⟨j0, hj0r, hne, hle⟩
    let r0 : Fin n := ⟨r, hrn⟩
    let z : Fin n := ⟨0, hn⟩
    apply solvable_colPerm (Equiv.swap r0 j0)
    set B := A.submatrix id (Equiv.swap r0 j0)
    have hswap0 : Equiv.swap r0 j0 z = z := by
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · intro h; have := congrArg Fin.val h; simp [z, r0] at this; omega
      · intro h; have := congrArg Fin.val h; simp [z] at this; omega
    have hBcol0 : ∀ i : Fin n, B i z = A i z := by
      intro i; simp [B, Matrix.submatrix_apply, hswap0]
    have hBdiv : ∀ i k, B z z ∣ B i k := by
      intro i k
      rw [hBcol0 z]
      exact hdiv i (Equiv.swap r0 j0 k)
    have hBcol0_zero : ∀ i : Fin n, i ≠ z → B i z = 0 := by
      intro i hi; rw [hBcol0 i]; exact hcol0 i hi
    have hBprev : ∀ i k : Fin n, i.val < r → i.val < k.val → B i k = 0 := by
      intro i k hir hik
      simp only [B, Matrix.submatrix_apply, id_eq]
      have hge : i.val < (Equiv.swap r0 j0 k).val := by
        by_cases hkr : k = r0
        · subst hkr; simp [Equiv.swap_apply_left]; omega
        · by_cases hkj : k = j0
          · subst hkj; simp [Equiv.swap_apply_right, r0]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hkr hkj]; exact hik
      exact hprev i (Equiv.swap r0 j0 k) hir hge
    have hBr0 : B r0 r0 = A r0 j0 := by
      simp [B, Matrix.submatrix_apply]
    have hBr0_ne : B r0 r0 ≠ 0 := by rw [hBr0]; exact hne
    have hBr0_le : (B r0 r0).natAbs ≤ m := by rw [hBr0]; exact hle
    by_cases hrem : ∃ k : Fin n, r < k.val ∧ ¬ (B r0 r0 ∣ B r0 k)
    · rcases hrem with ⟨k, hkr, hndiv⟩
      have hkne : k ≠ r0 := fun h => by subst h; simp [r0] at hkr
      have hkne0 : k ≠ z := fun h => by
        have := congrArg Fin.val h
        simp [z] at this
        omega
      set c : ℤ := -Int.ediv (B r0 k) (B r0 r0)
      apply solvable_colAdd hkne c
      set B1 := colAdd k r0 c B
      have hB1col0 : ∀ i : Fin n, B1 i z = B i z := by
        intro i; simp [B1, colAdd_apply, Ne.symm hkne0]
      have hB1div : ∀ i l, B1 z z ∣ B1 i l := by
        intro i l
        rw [hB1col0 z]
        simp only [B1, colAdd_apply]
        split_ifs
        · exact dvd_add (hBdiv i k) (dvd_mul_of_dvd_right (hBdiv i r0) c)
        · exact hBdiv i l
      have hB1col0_zero : ∀ i : Fin n, i ≠ z → B1 i z = 0 := by
        intro i hi; rw [hB1col0 i]; exact hBcol0_zero i hi
      have hB1prev : ∀ i l : Fin n, i.val < r → i.val < l.val → B1 i l = 0 := by
        intro i l hir hil
        simp only [B1, colAdd_apply]
        split_ifs with hlk
        · have h1 : B i k = 0 := hBprev i k hir (by omega)
          have h2 : B i r0 = 0 := hBprev i r0 hir hir
          rw [h1, h2, mul_zero, add_zero]
        · exact hBprev i l hir hil
      have hval : B1 r0 k = Int.emod (B r0 k) (B r0 r0) := by
        simp only [B1, colAdd_apply, ite_true, c]
        exact add_neg_ediv_mul_eq_emod (B r0 k) (B r0 r0)
      have hne1 : B1 r0 k ≠ 0 := by
        rw [hval]
        intro h0
        exact hndiv (Int.dvd_of_emod_eq_zero h0)
      have hlt1 : (B1 r0 k).natAbs < m := by
        rw [hval]
        exact lt_of_lt_of_le (natAbs_emod_lt hBr0_ne) hBr0_le
      exact ih (B1 r0 k).natAbs hlt1 B1 hB1div hB1col0_zero hB1prev ⟨k, by omega, hne1, le_rfl⟩
    · push Not at hrem
      exact solvable_clearRowR_aux hn r hr1 hrn Finset.univ B hBdiv hBcol0_zero hBprev hrem
        (fun k _ h => (h (Finset.mem_univ k)).elim) hcont

private lemma solvable_reduce_stepB {n : ℕ} (hn : 0 < n)
    (hcont : ∀ A' : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A' ⟨0, hn⟩ ⟨0, hn⟩ ∣ A' i j) →
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → A' i ⟨0, hn⟩ = 0) →
      (∀ i j : Fin n, i.val < j.val → A' i j = 0) →
      Solvable A') :
    ∀ k : ℕ, k < n → 1 ≤ k → ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A ⟨0, hn⟩ ⟨0, hn⟩ ∣ A i j) →
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → A i ⟨0, hn⟩ = 0) →
      (∀ i j : Fin n, i.val < n - k → i.val < j.val → A i j = 0) →
      Solvable A := by
  intro k
  induction k with
  | zero =>
    intro _ h1
    omega
  | succ k ih =>
    intro hkn _ A hdiv hcol0 hprev
    by_cases hk0 : k = 0
    · subst hk0
      refine hcont A hdiv hcol0 (fun i j hij => ?_)
      have hilt : i.val < n - 1 := by omega
      exact hprev i j hilt hij
    · have hr_ge : 1 ≤ n - (k + 1) := by omega
      have hrn : n - (k + 1) < n := by omega
      by_cases hall0 : ∀ j : Fin n, n - (k + 1) < j.val → A ⟨n - (k + 1), hrn⟩ j = 0
      · refine ih (by omega) (by omega) A hdiv hcol0 (fun i j hir hij => ?_)
        by_cases hlt : i.val < n - (k + 1)
        · exact hprev i j hlt hij
        · have hival : i.val = n - (k + 1) := by omega
          have hi : i = ⟨n - (k + 1), hrn⟩ := Fin.ext hival
          subst hi
          exact hall0 j (by omega)
      · push Not at hall0
        rcases hall0 with ⟨j0, hj0, hne0⟩
        refine solvable_clearRowR_wf hn (n - (k + 1)) hr_ge hrn ?_
          (A ⟨n - (k + 1), hrn⟩ j0).natAbs A hdiv hcol0 hprev ⟨j0, by omega, hne0, le_rfl⟩
        intro B hBdiv hBcol hBprev
        refine ih (by omega) (by omega) B hBdiv hBcol (fun i j hir hij => ?_)
        exact hBprev i j (by omega) hij

private def buildX {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (p k : ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j =>
    if i.val = m ∧ j.val = 0 then (-1 : ℤ) ^ m * p
    else if j.val = i.val + 1 then 1
    else if i.val = j.val ∧ 1 ≤ i.val ∧ i.val < m then A i i - 1
    else if i.val = m ∧ j.val = m then A i i + (-1 : ℤ) ^ (m + 1) * k
    else if 1 ≤ j.val ∧ j.val < i.val then A i j
    else 0

private lemma det_buildX {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (p k : ℤ) :
    (buildX A p k).det = p := by
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (Fin.last m)]
  · have hlast : buildX A p k (Fin.last m) 0 = (-1 : ℤ) ^ m * p := by
      simp [buildX]
    have hsub : ((buildX A p k).submatrix (Fin.last m).succAbove Fin.succ).det = 1 := by
      let M := (buildX A p k).submatrix (Fin.last m).succAbove Fin.succ
      have htri : M.BlockTriangular OrderDual.toDual := by
        intro r c hrc
        have hlt : r.val < c.val := hrc
        simp only [M, Matrix.submatrix_apply, Fin.succAbove_last, buildX]
        have hrm : r.val < m := r.isLt
        have hr : r.castSucc.val = r.val := rfl
        have hc : c.succ.val = c.val + 1 := rfl
        split_ifs <;> omega
      rw [Matrix.det_of_isLowerTriangular M htri]
      refine Finset.prod_eq_one (fun r _ => ?_)
      simp only [M, Matrix.submatrix_apply, Fin.succAbove_last, buildX]
      have hrm : r.val < m := r.isLt
      have hr : r.castSucc.val = r.val := rfl
      have hc : r.succ.val = r.val + 1 := rfl
      split_ifs <;> omega
    rw [hlast, hsub, Fin.val_last, mul_one]
    calc (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * p) = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * p := by ring
      _ = p := by rw [neg_one_pow_mul_self, one_mul]
  · intro i _ hi
    have him : i.val ≠ m := fun h => hi (Fin.ext h)
    have hXi0 : buildX A p k i 0 = 0 := by
      simp only [buildX, Fin.val_zero]
      split_ifs <;> simp only [and_true] at * <;> (try contradiction) <;> omega
    rw [hXi0, mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma det_sub_buildX {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hcol0 : ∀ i : Fin (m + 1), i ≠ 0 → A i 0 = 0)
    (hupper : ∀ i j : Fin (m + 1), i.val < j.val → A i j = 0)
    (p q k : ℤ) (hk : p - (-1 : ℤ) ^ (m + 1) * q = A 0 0 * k) :
    (A - buildX A p k).det = q := by
  set Y := A - buildX A p k
  rw [Matrix.det_succ_column_zero]
  have h0ne : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hsum :
      (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) * Y i 0 * (Y.submatrix i.succAbove Fin.succ).det) =
      (-1 : ℤ) ^ ((0 : Fin (m + 1)) : ℕ) * Y 0 0 *
        (Y.submatrix (0 : Fin (m + 1)).succAbove Fin.succ).det +
      (-1 : ℤ) ^ (Fin.last m : ℕ) * Y (Fin.last m) 0 *
        (Y.submatrix (Fin.last m).succAbove Fin.succ).det := by
    have hmem : ({(0 : Fin (m + 1)), Fin.last m} : Finset (Fin (m + 1))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hmem]
    · exact Finset.sum_pair h0ne
    · intro i _ hi
      have hi0 : i ≠ 0 := fun h => hi (by simp [h])
      have hil : i ≠ Fin.last m := fun h => hi (by simp [h])
      have him : i.val ≠ m := fun h => hil (Fin.ext h)
      have hYi0 : Y i 0 = 0 := by
        simp only [Y, Matrix.sub_apply, hcol0 i hi0, buildX, Fin.val_zero]
        split_ifs <;> simp only [and_true] at * <;> (try contradiction) <;> omega
      rw [hYi0, mul_zero, zero_mul]
  rw [hsum]
  have hY00 : Y 0 0 = A 0 0 := by
    simp only [Y, Matrix.sub_apply, buildX, Fin.val_zero]
    split_ifs <;> simp only [true_and, and_true] at * <;> omega
  have hYl0 : Y (Fin.last m) 0 = -((-1 : ℤ) ^ m * p) := by
    simp only [Y, Matrix.sub_apply, hcol0 (Fin.last m) (Ne.symm h0ne), buildX,
      Fin.val_last, Fin.val_zero, zero_sub]
    simp
  have hdet0 : (Y.submatrix (0 : Fin (m + 1)).succAbove Fin.succ).det =
      -((-1 : ℤ) ^ (m + 1) * k) := by
    let M0 := Y.submatrix (0 : Fin (m + 1)).succAbove Fin.succ
    have htri : M0.BlockTriangular id := by
      intro r c hrc
      have hlt : c.val < r.val := hrc
      simp only [M0, Matrix.submatrix_apply, Fin.succAbove_zero, Y, Matrix.sub_apply, buildX]
      have hr : r.succ.val = r.val + 1 := rfl
      have hc : c.succ.val = c.val + 1 := rfl
      have hrm : r.val < m := r.isLt
      split_ifs <;> omega
    rw [Matrix.det_of_isUpperTriangular htri]
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    rw [Finset.prod_eq_single lastIdx]
    · simp only [M0, Matrix.submatrix_apply, Fin.succAbove_zero, Y, Matrix.sub_apply, buildX]
      have hr : lastIdx.succ.val = m := by simp [lastIdx]; omega
      split_ifs <;> omega
    · intro r _ hrne
      have hrl : r.val < m - 1 := by
        have h1 := r.isLt
        have h2 : r.val ≠ m - 1 := fun h => hrne (Fin.ext h)
        omega
      simp only [M0, Matrix.submatrix_apply, Fin.succAbove_zero, Y, Matrix.sub_apply, buildX]
      have hr : r.succ.val = r.val + 1 := rfl
      split_ifs <;> (try simp only [true_and] at *) <;> omega
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet1 : (Y.submatrix (Fin.last m).succAbove Fin.succ).det = (-1 : ℤ) ^ m := by
    let M1 := Y.submatrix (Fin.last m).succAbove Fin.succ
    have htri : M1.BlockTriangular OrderDual.toDual := by
      intro r c hrc
      have hlt : r.val < c.val := hrc
      simp only [M1, Matrix.submatrix_apply, Fin.succAbove_last, Y, Matrix.sub_apply, buildX]
      have hA0 : A r.castSucc c.succ = 0 := hupper r.castSucc c.succ (by
        change r.val < c.val + 1; omega)
      have hr : r.castSucc.val = r.val := rfl
      have hc : c.succ.val = c.val + 1 := rfl
      have hrm : r.val < m := r.isLt
      rw [hA0]
      split_ifs <;> omega
    rw [Matrix.det_of_isLowerTriangular M1 htri]
    have hdiag : ∀ r : Fin m, M1 r r = -1 := by
      intro r
      simp only [M1, Matrix.submatrix_apply, Fin.succAbove_last, Y, Matrix.sub_apply, buildX]
      have hA0 : A r.castSucc r.succ = 0 := hupper r.castSucc r.succ (by
        change r.val < r.val + 1; omega)
      have hr : r.castSucc.val = r.val := rfl
      have hc : r.succ.val = r.val + 1 := rfl
      have hrm : r.val < m := r.isLt
      rw [hA0]
      split_ifs <;> omega
    simp [hdiag]
  rw [hY00, hYl0, hdet0, hdet1, Fin.val_zero, pow_zero, one_mul, Fin.val_last]
  have hsign1 : (-1 : ℤ) ^ m * -((-1 : ℤ) ^ m * p) * (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m + 1) * p := by
    have h1 : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := neg_one_pow_mul_self m
    rw [pow_succ]
    calc (-1 : ℤ) ^ m * -((-1 : ℤ) ^ m * p) * (-1 : ℤ) ^ m
        = -(((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m * p)) := by ring
      _ = -((1 : ℤ) * ((-1 : ℤ) ^ m * p)) := by rw [h1]
      _ = (-1 : ℤ) ^ m * (-1 : ℤ) * p := by ring
  rw [hsign1]
  have hterm1 : A 0 0 * -((-1 : ℤ) ^ (m + 1) * k) = -((-1 : ℤ) ^ (m + 1) * (A 0 0 * k)) := by
    ring
  rw [hterm1, ← hk]
  have h2 : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1) = 1 := neg_one_pow_mul_self (m + 1)
  calc -((-1 : ℤ) ^ (m + 1) * (p - (-1 : ℤ) ^ (m + 1) * q)) + (-1 : ℤ) ^ (m + 1) * p
      = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1)) * q := by ring
    _ = q := by rw [h2, one_mul]

private lemma solvable_lowerTriangular {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hdivA : ∀ i j, A ⟨0, by omega⟩ ⟨0, by omega⟩ ∣ A i j)
    (hcol0 : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → A i ⟨0, by omega⟩ = 0)
    (hupper : ∀ i j : Fin n, i.val < j.val → A i j = 0) :
    Solvable A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  intro p q hdiv
  have hA00_dvd_gcd : A 0 0 ∣ matGcd A := dvd_matGcd hdivA
  have hA00_dvd : A 0 0 ∣ p - (-1 : ℤ) ^ (m + 1) * q := dvd_trans hA00_dvd_gcd hdiv
  rcases hA00_dvd with ⟨k, hk⟩
  refine ⟨buildX A p k, A - buildX A p k, add_sub_cancel _ _, det_buildX hm A p k, ?_⟩
  exact det_sub_buildX hm A hcol0 hupper p q k hk

private lemma solvable_zero {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, A i j = 0) : Solvable A := by
  intro p q hdiv
  have hgcd0 : matGcd A = 0 := by
    have h0 : (0 : ℤ) ∣ matGcd A := dvd_matGcd (fun i j => by rw [hA i j])
    exact zero_dvd_iff.mp h0
  rw [hgcd0, zero_dvd_iff] at hdiv
  have hpq : p = (-1 : ℤ) ^ n * q := sub_eq_zero.mp hdiv
  let z : Fin n := ⟨0, by omega⟩
  let X : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun i => if i = z then p else 1)
  refine ⟨X, -X, ?_, ?_, ?_⟩
  · ext i j
    simp [Matrix.add_apply, Matrix.neg_apply, hA i j]
  · rw [Matrix.det_diagonal, Finset.prod_eq_single z]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_diagonal, Finset.prod_eq_single z]
    · simp only [ite_true, hpq]
      calc (-1 : ℤ) ^ n * ((-1 : ℤ) ^ n * q) = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) * q := by ring
        _ = q := by rw [neg_one_pow_mul_self, one_mul]
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sufficient {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    Solvable A := by
  by_cases hzero : ∀ i j : Fin n, A i j = 0
  · exact solvable_zero hn A hzero
  · push Not at hzero
    rcases hzero with ⟨i0, j0, hne⟩
    have hn0 : 0 < n := by omega
    refine solvable_reduce_stepA hn0 ?_ (A i0 j0).natAbs A ⟨i0, j0, hne, le_rfl⟩
    intro A1 hdiv1 hrow1 hcol1
    refine solvable_reduce_stepB hn0 (fun A2 hdiv2 hcol2 hupper2 =>
      solvable_lowerTriangular hn A2 hdiv2 hcol2 hupper2) (n - 1) (by omega) (by omega)
      A1 hdiv1 hcol1 (fun i j hir hij => ?_)
    have hi0 : i = ⟨0, hn0⟩ := Fin.ext (by change i.val = 0; omega)
    have hj0 : j ≠ ⟨0, hn0⟩ := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    subst hi0
    exact hrow1 j hj0

end Conjectures.Goldbach.R20MatrixHuWeiCriterionAux

theorem Conjectures.Goldbach.R20MatrixHuWeiCriterion : (by
    classical
    exact ∀ (n : ℕ), 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : ℤ),
      (∃ X Y : Matrix (Fin n) (Fin n) ℤ, X + Y = A ∧ X.det = p ∧ Y.det = q) ↔
        (Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)) ∣ p - (-1) ^ n * q) := by
  classical
  intro n hn A p q
  exact ⟨Conjectures.Goldbach.R20MatrixHuWeiCriterionAux.necessary A p q,
    Conjectures.Goldbach.R20MatrixHuWeiCriterionAux.sufficient hn A p q⟩
