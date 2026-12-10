import Mathlib

-- From Determinant.
section

open scoped BigOperators
open Matrix
namespace KCSevenDeterminant

private theorem sumExtend_inl {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {ι : Type*} {v : ι → V} (hv : LinearIndependent K v) (i : ι) :
    Module.Basis.sumExtend hv (Sum.inl i) = v i := by
  classical
  simp [Module.Basis.sumExtend]
  rfl

/-- The determinant gains a factor of p for each independent kernel vector modulo p. -/
theorem prime_pow_dvd_det_of_modular_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p k : ℕ} [Fact p.Prime] (M : Matrix ι ι ℤ) (v : Fin k → ι → ZMod p)
    (hv : LinearIndependent (ZMod p) v)
    (hzero : ∀ a, (M.map (Int.castRingHom (ZMod p))).mulVec (v a) = 0) :
    (p : ℤ) ^ k ∣ M.det := by
  classical
  let b := Module.Basis.sumExtend hv
  let β := Fin k ⊕ Module.Basis.sumExtendIndex hv
  let e : β ≃ ι := b.indexEquiv (Pi.basisFun (ZMod p) ι)
  let : Finite β := Finite.of_injective e e.injective
  let : Fintype (Module.Basis.sumExtendIndex hv) := Fintype.ofFinite _
  let A : Matrix β β ℤ := M.submatrix e e
  let Z : Matrix β β (ZMod p) := .of fun i j => b j (e i)
  let K : Matrix β β ℤ := .of fun i j => (Z i j).val
  let castInt := Int.castRingHom (ZMod p)
  have hK : K.map castInt = Z := by
    ext i j
    simp [K, castInt]
  have hz : LinearIndependent (ZMod p) Z.col := by
    let f : (ι → ZMod p) ≃ₗ[ZMod p] (β → ZMod p) :=
      LinearEquiv.funCongrLeft (ZMod p) (ZMod p) e
    exact b.linearIndependent.map' f.toLinearMap f.ker
  have hdetK : ¬(p : ℤ) ∣ K.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change castInt K.det ≠ 0
    rw [castInt.map_det]
    change (K.map castInt).det ≠ 0
    rw [hK]
    exact ((Matrix.isUnit_iff_isUnit_det Z).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hz)).ne_zero
  have hleft (i : β) (a : Fin k) : (p : ℤ) ∣ (A * K) i (Sum.inl a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((A * K).map castInt) i (Sum.inl a) = 0
    rw [Matrix.map_mul, hK, Matrix.mul_apply]
    have hs : (∑ j : β, (A.map castInt) i j * Z j (.inl a)) =
        ∑ j : ι, castInt (M (e i) j) * b (.inl a) j :=
      e.sum_comp (fun j => castInt (M (e i) j) * b (.inl a) j)
    rw [hs]
    have h := congrFun (hzero a) (e i)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    simpa [A, Z, b, sumExtend_inl] using h
  let C : Matrix β β ℤ := .of fun i j =>
    match j with
    | .inl a => (A * K) i (.inl a) / (p : ℤ)
    | .inr t => (A * K) i (.inr t)
  let s : β → ℤ := Sum.elim (fun _ => (p : ℤ)) (fun _ => 1)
  have hFactor : A * K = .of (fun i j => s j * C i j) := by
    ext i j
    cases j with
    | inl a =>
        change _ = (p : ℤ) * ((A * K) i (.inl a) / (p : ℤ))
        rw [Int.mul_ediv_cancel' (hleft i a)]
    | inr t => simp [C, s]
  have hprod : (∏ i : β, s i) = (p : ℤ) ^ k := by
    simp [β, s, Fintype.prod_sum_type]
  have hd : (p : ℤ) ^ k ∣ A.det * K.det := by
    rw [← Matrix.det_mul, hFactor, Matrix.det_mul_row, hprod]
    exact dvd_mul_right _ _
  rw [Matrix.det_submatrix_equiv_self] at hd
  exact (Nat.prime_iff_prime_int.mp Fact.out).pow_dvd_of_dvd_mul_right k hdetK hd

open Polynomial

/-- The two blocks are the powers of the first coordinate and the same powers times the second. -/
def rectangleRow {R : Type*} [Semiring R] (k : ℕ) (x y : R) :
    Fin (k + 1) ⊕ Fin (k + 1) → R :=
  Sum.elim (fun j => x ^ (j : ℕ)) (fun j => x ^ (j : ℕ) * y)

noncomputable def shiftedPair {R : Type*} [CommRing R] {k : ℕ} (L U : R[X]) (a : Fin k) :
    Fin (k + 1) ⊕ Fin (k + 1) → R :=
  Sum.elim (fun j => ((X ^ (a : ℕ)) * -U).coeff j)
    (fun j => ((X ^ (a : ℕ)) * L).coeff j)

private theorem natDegree_shift_le {R : Type*} [CommRing R] {k : ℕ}
    {P : R[X]} (hP : P.natDegree ≤ 1) (a : Fin k) :
    (X ^ (a : ℕ) * P).natDegree ≤ k := by
  refine natDegree_mul_le.trans ?_
  have hx : (X ^ (a : ℕ) : R[X]).natDegree ≤ (a : ℕ) * (X : R[X]).natDegree :=
    natDegree_pow_le
  have ha := a.isLt
  have hx' : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
  have hx'' := Nat.mul_le_mul_left (a : ℕ) hx'
  omega

private theorem shiftedPair_independent {F : Type*} [Field F] {k : ℕ} (L U : F[X])
    (hL : L.natDegree ≤ 1) (hU : U.natDegree ≤ 1) (hnonzero : L ≠ 0 ∨ U ≠ 0) :
    LinearIndependent F (shiftedPair (k := k) L U) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let f : F[X] := ∑ a : Fin k, C (c a) * X ^ (a : ℕ)
  have hm (P : F[X]) (hdeg : P.natDegree ≤ 1)
      (hcoeff : ∀ j : Fin (k + 1), ∑ a : Fin k, c a * (X ^ (a : ℕ) * P).coeff j = 0) :
      f * P = 0 := by
    ext j
    have hrewrite : (f * P).coeff j = ∑ a : Fin k, c a * (X ^ (a : ℕ) * P).coeff j := by
      simp [f, Finset.sum_mul, mul_assoc, coeff_C_mul]
    rw [hrewrite, coeff_zero]
    by_cases hj : j < k + 1
    · exact hcoeff ⟨j, hj⟩
    · apply Finset.sum_eq_zero
      intro a _
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_shift_le hdeg a).trans_lt (by omega)), mul_zero]
  have hf : f = 0 := by
    rcases hnonzero with hL' | hU'
    · refine (mul_eq_zero.mp (hm L hL ?_)).resolve_right hL'
      intro j
      simpa [shiftedPair, Finset.sum_apply] using congrFun hc (Sum.inr j)
    · refine (mul_eq_zero.mp (hm (-U) (by simpa using hU) ?_)).resolve_right (neg_ne_zero.mpr hU')
      intro j
      simpa [shiftedPair, Finset.sum_apply] using congrFun hc (Sum.inl j)
  intro a
  have hca := congrArg (fun p : F[X] => p.coeff a) hf
  rw [coeff_zero] at hca
  calc
    c a = f.coeff a := by
      classical
      simp only [f, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [(Fin.val_ne_of_ne hba).symm]
      · simp
    _ = 0 := hca

theorem shiftedPair_orthogonal {F : Type*} [Field F] {k : ℕ} (L U : F[X])
    (hL : L.natDegree ≤ 1) (hU : U.natDegree ≤ 1)
    (a : Fin k) (x y : F) (h : L.eval x * y = U.eval x) :
    rectangleRow k x y ⬝ᵥ shiftedPair L U a = 0 := by
  have hEval (P : F[X]) (hdeg : P.natDegree ≤ 1) :
      (X ^ (a : ℕ) * P).eval x =
        ∑ j : Fin (k + 1), (X ^ (a : ℕ) * P).coeff j * x ^ (j : ℕ) := by
    rw [eval_eq_sum_range' ((natDegree_shift_le hdeg a).trans_lt (Nat.lt_succ_self _))]
    exact (Fin.sum_univ_eq_sum_range (fun i => (X ^ (a : ℕ) * P).coeff i * x ^ i) (k + 1)).symm
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [rectangleRow, shiftedPair, Sum.elim_inl, Sum.elim_inr]
  have hleft := hEval (-U) (by simpa using hU)
  have hright := congrArg (fun z => z * y) (hEval L hL)
  simp only [eval_mul, eval_pow, eval_X, eval_neg, Finset.sum_mul] at hleft hright
  calc
    _ = (∑ j : Fin (k + 1), (X ^ (a : ℕ) * -U).coeff j * x ^ (j : ℕ)) +
        ∑ j : Fin (k + 1), ((X ^ (a : ℕ) * L).coeff j * x ^ (j : ℕ)) * y := by
          congr 1
          · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          · exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [← hleft, ← hright, mul_assoc, h]; ring


private theorem squarefree_pow_dvd_of_prime_pows {Q : ℕ} {d : ℤ} (hQ : Squarefree Q)
    (k : ℕ) (h : ∀ p : ℕ, p.Prime → p ∣ Q → (p : ℤ) ^ k ∣ d) :
    (Q : ℤ) ^ k ∣ d := by
  have hprod : (∏ p ∈ Q.primeFactors, (p : ℤ) ^ k) = (Q : ℤ) ^ k := by
    rw [Finset.prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hQ]
  rw [← hprod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have pp := (Nat.mem_primeFactors.mp hp).1
    have pq := (Nat.mem_primeFactors.mp hq).1
    have hnot : ¬ p ∣ q := by
      intro hdiv
      exact hpq ((Nat.dvd_prime pq).mp hdiv |>.resolve_left pp.ne_one)
    have hc : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd pp).mpr hnot
    exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)).pow
  · intro p hp
    exact h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1

/-- Congruences for an affine function of the second coordinate force prime-power divisibility
of the monomial determinant, even when the affine polynomials differ at each prime. -/
theorem rectangle_det_dvd_of_congruences {Q k : ℕ} (hQ : Squarefree Q)
    (x y : (Fin (k+1) ⊕ Fin (k+1)) → ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ Q → ∃ L U : (ZMod p)[X],
      L.natDegree ≤ 1 ∧ U.natDegree ≤ 1 ∧ (L ≠ 0 ∨ U ≠ 0) ∧
      ∀ i, L.eval (x i : ZMod p) * (y i : ZMod p) = U.eval (x i : ZMod p)) :
    (Q : ℤ) ^ k ∣ (Matrix.of (fun i => rectangleRow k (x i) (y i))).det := by
  apply squarefree_pow_dvd_of_prime_pows hQ
  intro p pp hpQ
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨L, U, hL, hU, hne, hrel⟩ := h p pp hpQ
  apply prime_pow_dvd_det_of_modular_kernel _ _ (shiftedPair_independent L U hL hU hne)
  intro a
  ext i
  have hcast : ((Matrix.of (fun i => rectangleRow k (x i) (y i))).map
      (Int.castRingHom (ZMod p))) i = rectangleRow k (x i : ZMod p) (y i : ZMod p) := by
    funext j
    cases j <;> simp [rectangleRow]
  simpa only [Matrix.mulVec, hcast, Pi.zero_apply] using
    shiftedPair_orthogonal L U hL hU a (x i) (y i) (hrel i)

end KCSevenDeterminant

end

-- From IntegerKernel.
section

open scoped BigOperators
open Function

namespace KcRectangle

/-- The Leibniz determinant bound with an individual height for each column. -/
theorem abs_det_le_factorial_mul_prod {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (B : Fin k → ℝ) (hM : ∀ i j, |(M i j : ℝ)| ≤ B j) :
    |(M.det : ℝ)| ≤ (k.factorial : ℝ) * ∏ j, B j := by
  classical
  rw [Matrix.det_apply']
  push_cast
  calc
    |∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, (M (σ j) j : ℝ)|
        ≤ ∑ σ : Equiv.Perm (Fin k),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, (M (σ j) j : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), ∏ j, B j := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hM (σ j) j)
    _ = (k.factorial : ℝ) * ∏ j, B j := by
      simp [Fintype.card_perm]

private theorem column_injective_of_det_ne_zero {ι : Type*} {n r : ℕ}
    {A : Matrix ι (Fin (n + 1)) ℤ} {f : Fin r → ι} {g : Fin r → Fin (n + 1)}
    (h : (A.submatrix f g).det ≠ 0) : Injective g := by
  intro i j hij
  by_contra hne
  exact h (Matrix.det_zero_of_column_eq hne (fun _ => by simp [hij]))

/-- A maximal nonzero minor produces a nonzero integer relation of bounded height
when every full-column minor vanishes. -/
theorem exists_integer_kernel_of_maximal_minor {ι : Type*} {n : ℕ}
    (A : Matrix ι (Fin (n + 1)) ℤ) (B : Fin (n + 1) → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hA : ∀ i j, |(A i j : ℝ)| ≤ B j)
    (hvanish : ∀ f : Fin (n + 1) → ι, (A.submatrix f id).det = 0) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧
      (∀ i, ∑ j, A i j * v j = 0) ∧
      ∀ j, |(v j : ℝ)| ≤ (n.factorial : ℝ) * ∏ j, B j := by
  classical
  let NonzeroMinor (k : ℕ) := ∃ (f : Fin k → ι) (g : Fin k → Fin (n + 1)),
    (A.submatrix f g).det ≠ 0
  have h₀ : NonzeroMinor 0 := ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_isEmpty]⟩
  have hfull : ¬NonzeroMinor (n + 1) := by
    rintro ⟨f, g, hdet⟩
    have hg : Injective g := column_injective_of_det_ne_zero hdet
    let e : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective g
      (Finite.injective_iff_bijective.mp hg)
    have he : A.submatrix f g = (A.submatrix f id).submatrix id e := by
      ext i j
      rfl
    rw [he, Matrix.det_permute', hvanish, mul_zero] at hdet
    exact hdet rfl
  let r := Nat.findGreatest NonzeroMinor (n + 1)
  have hr : r < n + 1 := lt_of_le_of_ne (Nat.findGreatest_le (P := NonzeroMinor) (n + 1)) (fun h =>
    hfull (h ▸ (Nat.findGreatest_spec (Nat.zero_le (n + 1)) h₀ : NonzeroMinor r)))
  obtain ⟨f, g, hdet⟩ : NonzeroMinor r := Nat.findGreatest_spec (Nat.zero_le (n + 1)) h₀
  have hg : Injective g := column_injective_of_det_ne_zero hdet
  have hnonsurj : ¬Surjective g := by
    intro hsurj
    have := Fintype.card_le_of_surjective g hsurj
    simp only [Fintype.card_fin] at this
    exact (not_le_of_gt hr) this
  simp only [Surjective, not_forall, not_exists] at hnonsurj
  obtain ⟨j₀, hj₀⟩ := hnonsurj
  let columns : Fin (r + 1) → Fin (n + 1) := Fin.cons j₀ g
  have hcolumns : Injective columns := Fin.cons_injective_of_injective
    (fun ⟨j, hj⟩ => hj₀ j hj) hg
  let cof (j : Fin (r + 1)) : ℤ :=
    (-1) ^ (j : ℕ) * (A.submatrix f (columns ∘ j.succAbove)).det
  let v (j : Fin (n + 1)) : ℤ := ∑ k, if columns k = j then cof k else 0
  have hv (j : Fin (r + 1)) : v (columns j) = cof j := by
    simp [v, hcolumns.eq_iff]
  have hv₀ : v (columns 0) = (A.submatrix f g).det := by
    rw [hv]
    simp [cof, columns, Function.comp_def]
  refine ⟨v, fun h => hdet (hv₀ ▸ congrFun h (columns 0)), ?_, ?_⟩
  · intro i
    have hminor : (A.submatrix (Fin.cons i f) columns).det = 0 := by
      by_contra h
      exact Nat.findGreatest_is_greatest (P := NonzeroMinor) (Nat.lt_succ_self r) hr
        ⟨Fin.cons i f, columns, h⟩
    rw [Matrix.det_succ_row_zero] at hminor
    calc
      ∑ j, A i j * v j = ∑ k, A i (columns k) * cof k := by
        simp only [v, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]
      _ = 0 := by
        convert hminor using 1
        apply Finset.sum_congr rfl
        intro j _
        simp only [cof, Matrix.submatrix_submatrix, Matrix.submatrix_apply, Fin.cons_zero,
          Function.comp_def, Fin.cons_succ]
        ring
  · have hprod : 0 ≤ ∏ j, B j :=
      Finset.prod_nonneg fun j _ => (zero_le_one : (0 : ℝ) ≤ 1).trans (hB j)
    intro j
    by_cases hj : j ∈ Set.range columns
    · obtain ⟨k, rfl⟩ := hj
      rw [hv]
      simp only [cof, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hinj : Injective (columns ∘ k.succAbove) :=
        hcolumns.comp Fin.succAbove_right_injective
      have hbprod : (∏ l, B ((columns ∘ k.succAbove) l)) ≤ ∏ j, B j := by
        rw [← Finset.prod_image hinj.injOn]
        exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun l _ => (zero_le_one : (0 : ℝ) ≤ 1).trans (hB l)) (fun l _ _ => hB l)
      exact (abs_det_le_factorial_mul_prod _ _ (fun i l => hA (f i) ((columns ∘ k.succAbove) l))).trans
        (mul_le_mul (by exact_mod_cast Nat.factorial_le (Nat.le_of_lt_succ hr)) hbprod
          (Finset.prod_nonneg fun l _ => (zero_le_one : (0 : ℝ) ≤ 1).trans (hB _))
          (Nat.cast_nonneg _))
    · have hvj : v j = 0 := by
        simp [v, show ∀ k, columns k ≠ j from fun k h => hj ⟨k, h⟩]
      rw [hvj, Int.cast_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hprod


end KcRectangle

end
