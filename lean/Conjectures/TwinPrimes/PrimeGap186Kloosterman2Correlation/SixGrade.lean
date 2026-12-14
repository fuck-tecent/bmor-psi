import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixSplit
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixGrade.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Filtrations and traces on both terms of the graded splitting. -/
noncomputable section
namespace Dwork.Birch.Split

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- The map on each graded piece of degree d is the scalar t^d. -/
def Graded (w : ι → ℕ) (t : R) (M : Matrix ι ι R) : Prop :=
  ∀ i j, w i ≤ w j → M i j = if i = j then t ^ w j else 0

omit [Fintype ι] in
lemma Graded.diag {w : ι → ℕ} {t : R} {M : Matrix ι ι R}
    (h : Graded w t M) (i : ι) : M i i = t ^ w i := by
  simpa using h i i le_rfl

omit [Fintype ι] in
lemma Graded.zero {w : ι → ℕ} {t : R} {M : Matrix ι ι R}
    (h : Graded w t M) {i j : ι} (hne : i ≠ j) (hw : w i ≤ w j) : M i j = 0 := by
  simpa [hne] using h i j hw

lemma Graded.det_ne_zero {K : Type*} [Field K] {w : ι → ℕ} {t : K} {M : Matrix ι ι K}
    (h : Graded w t M) (ht : t ≠ 0) : M.det ≠ 0 := by
  classical
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hs : (Finset.univ.filter (fun i => v i ≠ 0)).Nonempty := by
    by_contra hn
    apply hv
    ext i
    by_contra hi
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ w hs
  have hi' := (Finset.mem_filter.mp hi).2
  have hvz := congrFun he i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i, h.diag] at hvz
  · exact mul_ne_zero (pow_ne_zero _ ht) hi' hvz
  · intro j hj hji
    by_cases h0 : v j = 0
    · simp [h0]
    rw [h.zero (Ne.symm hji) (hmin j (Finset.mem_filter.mpr ⟨hj, h0⟩)), zero_mul]
  · simp

lemma Graded.mul {w : ι → ℕ} {t u : R} {M N : Matrix ι ι R}
    (h : Graded w t M) (h' : Graded w u N) : Graded w (t*u) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [h'.diag, h _ _ hij, mul_pow]
    split <;> simp
  · intro k _ hkj
    by_cases hk : w k ≤ w j
    · rw [h'.zero hkj hk, mul_zero]
    · have hlt := hij.trans_lt (not_le.mp hk)
      rw [h.zero (ne_of_apply_ne w hlt.ne) hlt.le, zero_mul]
  · simp

lemma Graded.pow {w : ι → ℕ} {t : R} {M : Matrix ι ι R}
    (h : Graded w t M) (n : ℕ) : Graded w (t^n) (M^n) := by
  induction n with
  | zero =>
    intro i j _
    rw [pow_zero, Matrix.one_apply, pow_zero, one_pow]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

omit [Fintype κ] in
lemma Graded.cut {w : ι → ℕ} {v : κ → ℕ} {t : R} {M : Matrix ι ι R}
    (h : Graded w t M) (A : Matrix κ ι R) (B : Matrix ι κ R)
    (hid : A * B = 1)
    (hA : ∀ i j, A i j ≠ 0 → v i = w j)
    (hB : ∀ i j, B i j ≠ 0 → w i = v j) :
    Graded v t (A * M * B) := by
  intro i j hij
  calc
    _ = (A * ((t ^ v j) • (1 : Matrix ι ι R)) * B) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hb : B b j = 0
      · rw [hb, mul_zero, mul_zero]
      apply congrArg (· * B b j)
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases ha : A i a = 0
      · rw [ha, zero_mul, zero_mul]
      have hab : w a ≤ w b := by rwa [← hA i a ha, hB b j hb]
      rw [h _ _ hab, hB b j hb, Matrix.smul_apply, Matrix.one_apply]
      split <;> simp
    _ = _ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hid, Matrix.smul_apply, Matrix.one_apply]
      split <;> simp

theorem inc_weight {i : I9} {j : Fin 6} (h : (inc (R := R)) i j ≠ 0) :
    wt9 i = wt6 j := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> fin_cases j <;> first | rfl | exact (h rfl).elim

theorem pr_weight {j : I9} {i : Fin 6} (h : (pr (R := R)) i j ≠ 0) :
    wt6 i = wt9 j := by
  rcases j with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> first | rfl | exact (h rfl).elim

theorem quotient_weight {j : I9} {i : Fin 3} (h : (quotient (R := R)) i j ≠ 0) :
    i.val = wt9 j := by
  rcases j with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> first | rfl | exact (h rfl).elim

theorem lift3_weight {i : I9} {j : Fin 3} (h : (lift3 (R := R)) i j ≠ 0) :
    wt9 i = j.val := by
  simp [lift3] at h
  simp [wt9, h.1, h.2]

lemma Graded.cut6_grade {t : R} {M : Matrix I9 I9 R} (h : Graded wt9 t M) :
    Graded wt6 t (cut6 M) :=
  h.cut _ _ (pr_inc R) (fun _ _ => pr_weight) (fun _ _ => inc_weight)

lemma Graded.cut3_grade {t : R} {M : Matrix I9 I9 R} (h : Graded wt9 t M) :
    Graded Fin.val t (cut3 M) :=
  h.cut _ _ (quotient_lift3 R) (fun _ _ => quotient_weight) (fun _ _ => lift3_weight)

lemma Graded.trace3 {t : R} {M : Matrix (Fin 3) (Fin 3) R} (h : Graded Fin.val t M) :
    Matrix.trace M = 1 + t + t ^ 2 := by
  simp [Matrix.trace, Matrix.diag_apply, h.diag, Fin.sum_univ_three]

open scoped Kronecker
lemma Graded.pair {t : R} {M : Matrix (Fin 3) (Fin 3) R} (h : Graded Fin.val t M) :
    Graded wt9 t (M ⊗ₖ M) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [wt9, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  intro hle
  by_cases ha : a.val < c.val
  · rw [h.zero (ne_of_apply_ne Fin.val ha.ne) ha.le, zero_mul, ite_eq_right]
    exact fun he => ha.ne (congrArg Fin.val he.1)
  by_cases hb : b.val < d.val
  · rw [h.zero (ne_of_apply_ne Fin.val hb.ne) hb.le, mul_zero, ite_eq_right]
    exact fun he => hb.ne (congrArg Fin.val he.2)
  have hac : a = c := Fin.ext (by omega)
  have hbd : b = d := Fin.ext (by omega)
  simp [hac, hbd, h.diag, pow_add]

end Dwork.Birch.Split
