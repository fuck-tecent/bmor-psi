import Mathlib

section
namespace Pgram1

variable {F : Type} [Field F]

lemma one_ne_neg_one [NeZero (2 : F)] : (1 : F) ≠ -1 := by
  intro h
  apply NeZero.ne (2 : F)
  linear_combination h

lemma neg_one_ne_one [NeZero (2 : F)] : (-1 : F) ≠ 1 := fun h => one_ne_neg_one h.symm

lemma s_eq [NeZero (2 : F)] (x y : Quaternion F) :
    (1 / 2 : F) * (x * star y + star (x * star y)).re
      = x.re*y.re + x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have key : (x * star y + star (x * star y)).re
      = 2 * (x.re*y.re + x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK) := by
    simp
    ring
  rw [key, ← mul_assoc, one_div, inv_mul_cancel₀ h2, one_mul]

lemma s_left (a x y : Quaternion F) :
    (a*x).re*(a*y).re + (a*x).imI*(a*y).imI + (a*x).imJ*(a*y).imJ + (a*x).imK*(a*y).imK
      = Quaternion.normSq a * (x.re*y.re + x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK) := by
  rw [Quaternion.normSq_def']
  simp
  ring

lemma s_right (a x y : Quaternion F) :
    (x*a).re*(y*a).re + (x*a).imI*(y*a).imI + (x*a).imJ*(y*a).imJ + (x*a).imK*(y*a).imK
      = Quaternion.normSq a * (x.re*y.re + x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK) := by
  rw [Quaternion.normSq_def']
  simp
  ring

lemma normSq_i (i : Quaternion F) (hi : i = ⟨0, 1, 0, 0⟩) : Quaternion.normSq i = 1 := by
  subst hi
  rw [Quaternion.normSq_def']
  simp

lemma normSq_j (j : Quaternion F) (hj : j = ⟨0, 0, 1, 0⟩) : Quaternion.normSq j = 1 := by
  subst hj
  rw [Quaternion.normSq_def']
  simp

lemma ii (i : Quaternion F) (hi : i = ⟨0, 1, 0, 0⟩) : i * i = -1 := by
  subst hi
  ext <;> simp

lemma jj (j : Quaternion F) (hj : j = ⟨0, 0, 1, 0⟩) : j * j = -1 := by
  subst hj
  ext <;> simp

lemma ji (i j : Quaternion F) (hi : i = ⟨0, 1, 0, 0⟩) (hj : j = ⟨0, 0, 1, 0⟩) :
    j * i = -(i * j) := by
  subst hi hj
  ext <;> simp

lemma closure_eq (i j : Quaternion F) (hi : i = ⟨0, 1, 0, 0⟩) (hj : j = ⟨0, 0, 1, 0⟩) :
    (Submonoid.closure {i, j} : Set (Quaternion F)) = {1, -1, i, -i, j, -j, i*j, -(i*j)} := by
  have hii : i * i = -1 := ii i hi
  have hjj : j * j = -1 := jj j hj
  have hji : j * i = -(i * j) := ji i j hi hj
  have hkj : i * j * j = -i := by rw [mul_assoc, hjj, mul_neg, mul_one]
  have hki : i * j * i = j := by
    rw [mul_assoc, hji, mul_neg, ← mul_assoc, hii, neg_mul, one_mul, neg_neg]
  apply Set.Subset.antisymm
  · intro x hx
    rw [SetLike.mem_coe] at hx
    induction hx using Submonoid.closure_induction_right with
    | one => simp
    | mul_right x _ y hy ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih hy
      rcases ih with h | h | h | h | h | h | h | h <;> rcases hy with h' | h' <;> rw [h, h'] <;>
        simp only [neg_mul, mul_neg, neg_neg, one_mul, mul_one, hii, hjj, hji, hkj, hki,
          Set.mem_insert_iff, Set.mem_singleton_iff, eq_self_iff_true, true_or, or_true]
  · have hmi : i ∈ Submonoid.closure ({i, j} : Set (Quaternion F)) :=
      Submonoid.subset_closure (by simp)
    have hmj : j ∈ Submonoid.closure ({i, j} : Set (Quaternion F)) :=
      Submonoid.subset_closure (by simp)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe]
    rcases hx with h | h | h | h | h | h | h | h <;> rw [h]
    · exact one_mem _
    · rw [← hii]
      exact mul_mem hmi hmi
    · exact hmi
    · rw [← hkj]
      exact mul_mem (mul_mem hmi hmj) hmj
    · exact hmj
    · have e : -j = j * j * j := by rw [hjj, neg_mul, one_mul]
      rw [e]
      exact mul_mem (mul_mem hmj hmj) hmj
    · exact mul_mem hmi hmj
    · rw [← hji]
      exact mul_mem hmj hmi

lemma card_eq [NeZero (2 : F)] (i j : Quaternion F) (hi : i = ⟨0, 1, 0, 0⟩)
    (hj : j = ⟨0, 0, 1, 0⟩) :
    Nat.card (Submonoid.closure ({i, j} : Set (Quaternion F))) = 8 := by
  have h := closure_eq i j hi hj
  have e : Nat.card (Submonoid.closure ({i, j} : Set (Quaternion F))) =
      Nat.card ((Submonoid.closure ({i, j} : Set (Quaternion F)) : Set (Quaternion F))) := rfl
  rw [e, h, Nat.card_coe_set_eq]
  subst hi hj
  have h1 := one_ne_neg_one (F := F)
  have h2 := neg_one_ne_one (F := F)
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_singleton]
  all_goals simp [Quaternion.ext_iff, h1, h2]

lemma T_eq (i j : Quaternion F) (hi : i = ⟨0, 1, 0, 0⟩) (hj : j = ⟨0, 0, 1, 0⟩)
    (T : Quaternion F →ₗ[F] Quaternion F) (h1 : ∀ x, T (x*i) = T x*i)
    (h2 : ∀ x, T (x*j) = T x*j) (x : Quaternion F) : T x = T 1 * x := by
  have hx : x = x.re • (1 : Quaternion F) + x.imI • i + x.imJ • j + x.imK • (i*j) := by
    subst hi hj
    ext <;> simp
  have hTi : T i = T 1 * i := by rw [← h1, one_mul]
  have hTj : T j = T 1 * j := by rw [← h2, one_mul]
  have hTij : T (i*j) = T 1 * (i*j) := by rw [h2, hTi, mul_assoc]
  rw [hx]
  simp only [map_add, map_smul, hTi, hTj, hTij, mul_add, mul_smul_comm, mul_one]

end Pgram1

theorem gram_part1 : (∀ (F : Type) [Field F] [NeZero (2 : F)],
  let i : Quaternion F := ⟨0, 1, 0, 0⟩
  let j : Quaternion F := ⟨0, 0, 1, 0⟩
  let s := fun x y : Quaternion F => (1 / 2 : F) * (x * star y + star (x * star y)).re
  (∀ x y, s x y = x.re*y.re + x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK) ∧
  (∀ a x y, s (a*x) (a*y) = Quaternion.normSq a * s x y ∧
    s (x*a) (y*a) = Quaternion.normSq a * s x y) ∧
  Quaternion.normSq i = 1 ∧ Quaternion.normSq j = 1 ∧
  i*i = -1 ∧ j*j = -1 ∧ i*j = -(j*i) ∧
  (Submonoid.closure {i, j} : Set (Quaternion F)) = {1, -1, i, -i, j, -j, i*j, -(i*j)} ∧
  Nat.card (Submonoid.closure {i, j}) = 8 ∧
  ∀ T : Quaternion F →ₗ[F] Quaternion F,
    (∀ x, T (x*i) = T x*i) → (∀ x, T (x*j) = T x*j) → ∀ x, T x = T 1*x) := by
  intro F _ _ i j s
  have hi : i = (⟨0, 1, 0, 0⟩ : Quaternion F) := rfl
  have hj : j = (⟨0, 0, 1, 0⟩ : Quaternion F) := rfl
  have hs : ∀ x y, s x y = x.re*y.re + x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK :=
    fun x y => Pgram1.s_eq x y
  refine ⟨hs, ?_, Pgram1.normSq_i i hi, Pgram1.normSq_j j hj, Pgram1.ii i hi, Pgram1.jj j hj,
    ?_, Pgram1.closure_eq i j hi hj, Pgram1.card_eq i j hi hj, ?_⟩
  · intro a x y
    simp only [hs]
    exact ⟨Pgram1.s_left a x y, Pgram1.s_right a x y⟩
  · rw [Pgram1.ji i j hi hj, neg_neg]
  · intro T h1 h2 x
    exact Pgram1.T_eq i j hi hj T h1 h2 x
end

section
namespace Pgram2

lemma form_eq (x y : Quaternion ℚ) :
    (1 / 2 : ℚ) * (x * star y + star (x * star y)).re
      = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK := by
  simp
  ring

end Pgram2

theorem gram_part2 : (∀ x : Quaternion ℚ,
  let int := fun t : ℚ => ∃ z : ℤ, t = z
  let L := fun q : Quaternion ℚ => int q.re ∧ int q.imI ∧ int q.imJ ∧ int q.imK
  (∀ y, L y → int ((1 / 2 : ℚ) * (x * star y + star (x * star y)).re)) ↔ L x) := by
  intro x
  dsimp only
  simp only [Pgram2.form_eq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := h ⟨1, 0, 0, 0⟩ ⟨⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
      exact ⟨z, by simpa using hz⟩
    · obtain ⟨z, hz⟩ := h ⟨0, 1, 0, 0⟩ ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
      exact ⟨z, by simpa using hz⟩
    · obtain ⟨z, hz⟩ := h ⟨0, 0, 1, 0⟩ ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩⟩
      exact ⟨z, by simpa using hz⟩
    · obtain ⟨z, hz⟩ := h ⟨0, 0, 0, 1⟩ ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
      exact ⟨z, by simpa using hz⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ y ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩
    refine ⟨a * a' + b * b' + c * c' + d * d', ?_⟩
    rw [ha, hb, hc, hd, ha', hb', hc', hd']
    push_cast
    ring
end

section
theorem gram_part3 : (∀ (D : ℕ), 0 < D → D % 4 = 0 ∨ D % 4 = 1 →
  let e : ℤ := ↑(D % 4)
  let r := Real.sqrt D
  let w := fun s : ℝ => ![(1 : ℝ), ((e : ℝ) + s)/2]
  let C : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, e]
  (∀ i j, (C i j : ℝ) = (w r i * w r j - w (-r) i * w (-r) j) / r) ∧ C.det = -1) := by
  intro D hD _ e r w C
  have hr : r ≠ 0 := by
    have h0 : (0 : ℝ) < r := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    exact ne_of_gt h0
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [C, w] <;> field_simp <;> ring
  · simp only [C]
    rw [Matrix.det_fin_two_of]
    ring
end

section
namespace Pgram4

open Matrix

lemma coord_i (q : Quaternion ℤ) :
    (!![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0] : Matrix (Fin 4) (Fin 4) ℤ).mulVec
        ![q.re, q.imI, q.imJ, q.imK]
      = ![(q * (⟨0,1,0,0⟩ : Quaternion ℤ)).re, (q * (⟨0,1,0,0⟩ : Quaternion ℤ)).imI,
          (q * (⟨0,1,0,0⟩ : Quaternion ℤ)).imJ, (q * (⟨0,1,0,0⟩ : Quaternion ℤ)).imK] := by
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma coord_j (q : Quaternion ℤ) :
    (!![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0] : Matrix (Fin 4) (Fin 4) ℤ).mulVec
        ![q.re, q.imI, q.imJ, q.imK]
      = ![(q * (⟨0,0,1,0⟩ : Quaternion ℤ)).re, (q * (⟨0,0,1,0⟩ : Quaternion ℤ)).imI,
          (q * (⟨0,0,1,0⟩ : Quaternion ℤ)).imJ, (q * (⟨0,0,1,0⟩ : Quaternion ℤ)).imK] := by
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma ri_orth : (!![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0] : Matrix (Fin 4) (Fin 4) ℤ).transpose
    * !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

lemma rj_orth : (!![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0] : Matrix (Fin 4) (Fin 4) ℤ).transpose
    * !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

lemma det_A (C : Matrix (Fin 2) (Fin 2) ℤ) :
    (Matrix.fromBlocks 0 C (-C.transpose) 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).det
      = C.det * C.det := by
  have key : (Matrix.fromBlocks 0 C (-C.transpose) 0 :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).submatrix
      (Equiv.sumComm (Fin 2) (Fin 2)) id = Matrix.fromBlocks (-C.transpose) 0 0 C := by
    ext (i | i) (j | j) <;> rfl
  have hsign : Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by decide
  have h := Matrix.det_permute (Equiv.sumComm (Fin 2) (Fin 2))
    (Matrix.fromBlocks 0 C (-C.transpose) 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
  rw [key, hsign, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Matrix.det_transpose] at h
  simp only [Fintype.card_fin, Units.val_one, Int.cast_one, one_mul] at h
  norm_num at h
  linarith

lemma A_transpose (C : Matrix (Fin 2) (Fin 2) ℤ) :
    (Matrix.fromBlocks 0 C (-C.transpose) 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).transpose
      = -(Matrix.fromBlocks 0 C (-C.transpose) 0) := by
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

lemma E_transpose {n : Type*} (A : Matrix n n ℤ) (hA : A.transpose = -A) :
    (Matrix.kronecker A (1 : Matrix (Fin 4) (Fin 4) ℤ)).transpose
      = -(Matrix.kronecker A (1 : Matrix (Fin 4) (Fin 4) ℤ)) := by
  simp only [Matrix.kronecker]
  rw [← Matrix.kroneckerMap_transpose, hA, Matrix.transpose_one]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply]

lemma E_det (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) :
    (Matrix.kronecker A (1 : Matrix (Fin 4) (Fin 4) ℤ)).det = A.det ^ 4 := by
  simp only [Matrix.kronecker]
  rw [Matrix.det_kronecker]
  simp

lemma conj_E {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (r : Matrix (Fin 4) (Fin 4) ℤ) (hr : r.transpose * r = 1) :
    (Matrix.kronecker (1 : Matrix n n ℤ) r).transpose
        * Matrix.kronecker A (1 : Matrix (Fin 4) (Fin 4) ℤ) * Matrix.kronecker (1 : Matrix n n ℤ) r
      = Matrix.kronecker A (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  simp only [Matrix.kronecker]
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, hr]

lemma posdef_part (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
    (J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (h : ((A.map (Int.cast : ℤ → ℝ)) * J).PosDef) :
    let P := (Matrix.kronecker A (1 : Matrix (Fin 4) (Fin 4) ℤ)).map (Int.cast : ℤ → ℝ)
      * Matrix.kronecker J (1 : Matrix (Fin 4) (Fin 4) ℝ)
    P.transpose = P ∧ P.PosDef := by
  intro P
  have hmap : (Matrix.kronecker A (1 : Matrix (Fin 4) (Fin 4) ℤ)).map (Int.cast : ℤ → ℝ)
      = Matrix.kronecker (A.map (Int.cast : ℤ → ℝ)) (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hP : P = Matrix.kronecker (A.map (Int.cast : ℤ → ℝ) * J) (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    simp only [P]
    rw [hmap]
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hpd : P.PosDef := by
    rw [hP]
    exact Matrix.PosDef.kronecker h Matrix.PosDef.one
  refine ⟨?_, hpd⟩
  have hh := hpd.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  exact hh

end Pgram4

theorem gram_part4 : (∀ C : Matrix (Fin 2) (Fin 2) ℤ, C.det = 1 ∨ C.det = -1 →
  let A := Matrix.fromBlocks 0 C (-C.transpose) 0
  let I : Matrix (Fin 4) (Fin 4) ℤ := 1
  let E := Matrix.kronecker A I
  let ri : Matrix (Fin 4) (Fin 4) ℤ := !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0]
  let rj : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]
  let coord := fun q : Quaternion ℤ => ![q.re, q.imI, q.imJ, q.imK]
  (∀ q, ri.mulVec (coord q) = coord (q * ⟨0,1,0,0⟩) ∧
    rj.mulVec (coord q) = coord (q * ⟨0,0,1,0⟩)) ∧
  A.det = 1 ∧ E.transpose = -E ∧ E.det = A.det ^ 4 ∧ E.det = 1 ∧
  (∀ r, r = ri ∨ r = rj →
    let U := Matrix.kronecker (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) r
    r.transpose * r = I ∧ U.transpose * E * U = E) ∧
  ∀ J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
    ((A.map (Int.cast : ℤ → ℝ)) * J).PosDef →
    let P := E.map (Int.cast : ℤ → ℝ) * Matrix.kronecker J (1 : Matrix (Fin 4) (Fin 4) ℝ)
    P.transpose = P ∧ P.PosDef) := by
  intro C hC A I E ri rj coord
  have hdetA : A.det = 1 := by
    have h2 : A.det = C.det * C.det := Pgram4.det_A C
    rcases hC with h | h <;> rw [h2, h] <;> norm_num
  have hEdet : E.det = A.det ^ 4 := Pgram4.E_det A
  refine ⟨?_, hdetA, ?_, hEdet, ?_, ?_, ?_⟩
  · intro q
    exact ⟨Pgram4.coord_i q, Pgram4.coord_j q⟩
  · exact Pgram4.E_transpose A (Pgram4.A_transpose C)
  · rw [hEdet, hdetA]
    norm_num
  · intro r hr
    have hrr : r.transpose * r = I := by
      rcases hr with h | h
      · rw [h]
        exact Pgram4.ri_orth
      · rw [h]
        exact Pgram4.rj_orth
    exact ⟨hrr, Pgram4.conj_E A r hrr⟩
  · intro J hJ
    exact Pgram4.posdef_part A J hJ
end

section
theorem gram_part5 : (∀ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (S₁ S₂ : Matrix (Fin 4) (Fin 4) ℝ),
  A₁.PosDef → A₂.PosDef → S₁.PosDef → S₂.PosDef →
  (Matrix.kronecker A₁ S₁).PosDef ∧ (Matrix.kronecker A₂ S₂).PosDef) := by
  intro A₁ A₂ S₁ S₂ h₁ h₂ h₃ h₄
  exact ⟨Matrix.PosDef.kronecker h₁ h₃, Matrix.PosDef.kronecker h₂ h₄⟩
end


theorem Conjectures.Erdos.Merel2dQuaternionGramUnimodularSymplectic : ((∀ (F : Type) [Field F] [NeZero (2 : F)],
  let i : Quaternion F := ⟨0, 1, 0, 0⟩
  let j : Quaternion F := ⟨0, 0, 1, 0⟩
  let s := fun x y : Quaternion F => (1 / 2 : F) * (x * star y + star (x * star y)).re
  (∀ x y, s x y = x.re*y.re + x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK) ∧
  (∀ a x y, s (a*x) (a*y) = Quaternion.normSq a * s x y ∧
    s (x*a) (y*a) = Quaternion.normSq a * s x y) ∧
  Quaternion.normSq i = 1 ∧ Quaternion.normSq j = 1 ∧
  i*i = -1 ∧ j*j = -1 ∧ i*j = -(j*i) ∧
  (Submonoid.closure {i, j} : Set (Quaternion F)) = {1, -1, i, -i, j, -j, i*j, -(i*j)} ∧
  Nat.card (Submonoid.closure {i, j}) = 8 ∧
  ∀ T : Quaternion F →ₗ[F] Quaternion F,
    (∀ x, T (x*i) = T x*i) → (∀ x, T (x*j) = T x*j) → ∀ x, T x = T 1*x) ∧
(∀ x : Quaternion ℚ,
  let int := fun t : ℚ => ∃ z : ℤ, t = z
  let L := fun q : Quaternion ℚ => int q.re ∧ int q.imI ∧ int q.imJ ∧ int q.imK
  (∀ y, L y → int ((1 / 2 : ℚ) * (x * star y + star (x * star y)).re)) ↔ L x) ∧
(∀ (D : ℕ), 0 < D → D % 4 = 0 ∨ D % 4 = 1 →
  let e : ℤ := ↑(D % 4)
  let r := Real.sqrt D
  let w := fun s : ℝ => ![(1 : ℝ), ((e : ℝ) + s)/2]
  let C : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, e]
  (∀ i j, (C i j : ℝ) = (w r i * w r j - w (-r) i * w (-r) j) / r) ∧ C.det = -1) ∧
(∀ C : Matrix (Fin 2) (Fin 2) ℤ, C.det = 1 ∨ C.det = -1 →
  let A := Matrix.fromBlocks 0 C (-C.transpose) 0
  let I : Matrix (Fin 4) (Fin 4) ℤ := 1
  let E := Matrix.kronecker A I
  let ri : Matrix (Fin 4) (Fin 4) ℤ := !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0]
  let rj : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]
  let coord := fun q : Quaternion ℤ => ![q.re, q.imI, q.imJ, q.imK]
  (∀ q, ri.mulVec (coord q) = coord (q * ⟨0,1,0,0⟩) ∧
    rj.mulVec (coord q) = coord (q * ⟨0,0,1,0⟩)) ∧
  A.det = 1 ∧ E.transpose = -E ∧ E.det = A.det ^ 4 ∧ E.det = 1 ∧
  (∀ r, r = ri ∨ r = rj →
    let U := Matrix.kronecker (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) r
    r.transpose * r = I ∧ U.transpose * E * U = E) ∧
  ∀ J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
    ((A.map (Int.cast : ℤ → ℝ)) * J).PosDef →
    let P := E.map (Int.cast : ℤ → ℝ) * Matrix.kronecker J (1 : Matrix (Fin 4) (Fin 4) ℝ)
    P.transpose = P ∧ P.PosDef) ∧
(∀ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (S₁ S₂ : Matrix (Fin 4) (Fin 4) ℝ),
  A₁.PosDef → A₂.PosDef → S₁.PosDef → S₂.PosDef →
  (Matrix.kronecker A₁ S₁).PosDef ∧ (Matrix.kronecker A₂ S₂).PosDef)) := by
  exact ⟨gram_part1, gram_part2, gram_part3, gram_part4, gram_part5⟩
