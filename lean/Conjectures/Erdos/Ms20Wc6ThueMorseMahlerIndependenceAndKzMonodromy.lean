import Mathlib

open Polynomial

set_option maxHeartbeats 1200000 in
theorem Conjectures.Erdos.Ms20Wc6ThueMorseMahlerIndependenceAndKzMonodromy : (
(∀ (k n : ℕ),
  n < 2 ^ k →
  let T_k : Polynomial ℤ :=
    (Finset.range k).prod (fun nu => (1 : Polynomial ℤ) - Polynomial.X ^ (2 ^ nu))
  T_k.coeff n = (-1 : ℤ) ^ ((Nat.digits 2 n).sum)) ∧
(∀ (A : Finset ℕ) (m : ℕ → ℤ) (P Q : Polynomial ℂ),
  (∀ a ∈ A, 1 ≤ a ∧ a % 2 = 1) →
  P ≠ 0 → Q ≠ 0 →
  (P.comp (Polynomial.X ^ 2)) * Q *
    (A.prod (fun a => ((1 : Polynomial ℂ) - Polynomial.X ^ a) ^ (Int.toNat (- m a)))) =
  P * (Q.comp (Polynomial.X ^ 2)) *
    (A.prod (fun a => ((1 : Polynomial ℂ) - Polynomial.X ^ a) ^ (Int.toNat (m a)))) →
  ∀ a ∈ A, m a = 0) ∧
(∀ (K : Type) [Field K] (W : FreeAlgebra K (Fin 2)),
  let e0 : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K (0 : Fin 2)
  (e0 * W = W * e0 ↔ ∃ P : Polynomial K, W = Polynomial.aeval e0 P))
) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · let T (k : ℕ) := ∏ j ∈ Finset.range k, ((1 : Polynomial ℤ) - X ^ (2^j))
    have nextT (k : ℕ) : T (k+1) = T k - T k * X ^ (2^k) := by
      unfold T
      rw [Finset.prod_range_succ, mul_sub, mul_one]
    have deg (k : ℕ) : (T k).natDegree < 2^k := by
      induction k with
      | zero => simp [T]
      | succ k ih =>
        rw [nextT, pow_succ]
        apply lt_of_le_of_lt (natDegree_sub_le _ _)
        have h : (T k * X^(2^k)).natDegree ≤ (T k).natDegree + ((X : Polynomial ℤ) ^ (2^k)).natDegree := natDegree_mul_le
        rw [natDegree_X_pow] at h
        omega
    intro k n hn
    change (T k).coeff n = _
    induction k generalizing n with
    | zero =>
      have : n = 0 := by simpa using hn
      subst n
      simp [T]
    | succ k ih =>
      rw [nextT, coeff_sub, coeff_mul_X_pow']
      by_cases h : n < 2^k
      · rw [ite_eq_right (not_le.mpr h), sub_zero, ih n h]
      · rw [pow_succ] at hn
        have lo := le_of_not_gt h
        have small : n - 2^k < 2^k := by omega
        rw [ite_eq_left lo, coeff_eq_zero_of_natDegree_lt ((deg k).trans_le lo),
          zero_sub, ih _ small]
        -- Add a high bit, padding the lower digits with zeroes.
        let a := n - 2^k
        have la := (Nat.digits_length_le_iff (by decide : 1 < 2) a).mpr small
        have hd := Nat.digits_append_zeroes_append_digits (n := a)
          (k := k - (Nat.digits 2 a).length) (by decide : 1 < 2) (by decide : 0 < 1)
        rw [Nat.add_sub_of_le la, mul_one, show a + 2^k = n by dsimp [a]; omega] at hd
        rw [← hd, List.sum_append, List.sum_append, show Nat.digits 2 1 = [1] by decide]
        simp [a, pow_succ]
  · intro A m P Q ha hp hq eq
    -- At a nonzero point composition with X² preserves the local order.
    have sq (p : Polynomial ℂ) (hn : p ≠ 0) (x : ℂ) (hx : x ≠ 0) :
        rootMultiplicity x (p.comp (X^2)) = rootMultiplicity (x^2) p := by
      obtain ⟨q,hp',hh⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hn (x^2)
      let n := rootMultiplicity (x^2) p
      let B := (X + C x)^n * q.comp (X^2)
      have bn : B.eval x ≠ 0 := by
        have e : q.eval (x^2) ≠ 0 := fun hz => hh (dvd_iff_isRoot.mpr hz)
        simp only [B, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_comp]
        exact mul_ne_zero (pow_ne_zero _ (by rwa [← two_mul, mul_ne_zero_iff,
          and_iff_right (by norm_num : (2:ℂ) ≠ 0)])) e
      have hB : B ≠ 0 := fun h => bn (by rw [h,eval_zero])
      have fac : p.comp (X^2) = (X-C x)^n * B := by
        calc
          _ = (((X - C (x^2)) ^ n) * q).comp (X^2) := congrArg (fun r => r.comp (X^2)) hp'
          _ = _ := by
            rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_pow,
              sq_sub_sq, mul_pow, mul_assoc, mul_left_comm]
            <;> rfl
      rw [fac, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hB),
        rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero (show ¬ B.IsRoot x from bn), add_zero]
    have nz (p : Polynomial ℂ) (h : p ≠ 0) : p.comp (X^2) ≠ 0 := by
      rw [← expand_eq_comp_X_pow]
      exact (map_ne_zero_iff _ (expand_injective (by decide : 0 < 2))).mpr h
    let F := fun f : ℕ → ℤ => ∏ j ∈ A, ((1 : Polynomial ℂ) - X^j)^(f j).toNat
    have fnz (f : ℕ → ℤ) : F f ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun j hj => pow_ne_zero _ ?_)
      exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp
        (by simpa using (X_pow_sub_C_ne_zero (ha j hj).1 (1:ℂ)))))
    by_contra bad
    push Not at bad
    obtain ⟨a,ha',hma⟩ := bad
    let S := A.filter fun j => m j ≠ 0
    have hs : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha',hma⟩⟩
    let k := S.max' hs
    obtain ⟨hk,hm⟩ := Finset.mem_filter.mp (show k ∈ S from S.max'_mem hs)
    obtain ⟨pos,odd⟩ := ha k hk
    let Z := primitiveRoots k ℂ
    have Zne : Z.Nonempty :=
      ⟨_, (mem_primitiveRoots pos).mpr (Complex.isPrimitiveRoot_exp k (by omega))⟩
    have closed (x : ℂ) (hx : x ∈ Z) : x^2 ∈ Z := by
      apply (mem_primitiveRoots pos).mpr
      apply ((mem_primitiveRoots pos).mp hx).pow_of_coprime
      rw [Nat.coprime_two_left]
      exact Nat.odd_iff.mpr odd
    -- Among nonzero exponents only the largest index can vanish here.
    have test (x : ℂ) (hx : x ∈ Z) (f : ℕ → ℤ)
        (h : ∀ j, m j = 0 → f j = 0) :
        0 < rootMultiplicity x (F f) ↔ 0 < f k := by
      have prim := (mem_primitiveRoots pos).mp hx
      rw [rootMultiplicity_pos (fnz f), IsRoot.def]
      simp only [F, eval_prod, eval_pow, eval_sub, eval_one, eval_X, Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨j,hj,hz⟩
        have hpos : 0 < f j := by
          by_contra hle
          rw [show (f j).toNat = 0 by omega, pow_zero] at hz
          exact one_ne_zero hz
        have hj' : j ∈ S := Finset.mem_filter.mpr ⟨hj,fun he => hpos.ne' (h j he)⟩
        have hel : x^j = 1 := (sub_eq_zero.mp (not_ne_iff.mp
          (fun hn => pow_ne_zero _ hn hz))).symm
        have ge := Nat.le_of_dvd (ha j hj).1 ((prim.pow_eq_one_iff_dvd j).mp hel)
        have le : j ≤ k := Finset.le_max' S j hj'
        rwa [le_antisymm ge le]
      · intro hpos
        exact ⟨k,hk,by rw [prim.pow_eq_one, sub_self, zero_pow (by omega)]⟩
    let D := fun x : ℂ => (rootMultiplicity x P : ℤ) - (rootMultiplicity x Q : ℤ)
    have bal (x : ℂ) (hx : x ∈ Z) :
        D (x^2) - D x = (rootMultiplicity x (F m) : ℤ) - rootMultiplicity x (F (-m)) := by
      have xne := ((mem_primitiveRoots pos).mp hx).ne_zero (by omega)
      change P.comp (X^2) * Q * F (-m) = P * Q.comp (X^2) * F m at eq
      have E := congrArg (rootMultiplicity x) eq
      rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (nz P hp) hq) (fnz (-m))),
        rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hp (nz Q hq)) (fnz m)),
        rootMultiplicity_mul (mul_ne_zero (nz P hp) hq),
        rootMultiplicity_mul (mul_ne_zero hp (nz Q hq)), sq P hp x xne, sq Q hq x xne] at E
      dsimp [D]
      omega
    -- The integer difference cannot increase or decrease everywhere on this finite set.
    rcases lt_or_gt_of_ne hm with neg | pos'
    · obtain ⟨x,hx,lo⟩ := Finset.exists_min_image Z D Zne
      have b := bal x hx
      have p := test x hx m (fun _ h => h)
      have q := test x hx (-m) (fun j h => by simp [h])
      rw [Pi.neg_apply] at q
      have := lo _ (closed x hx)
      omega
    · obtain ⟨x,hx,hi⟩ := Finset.exists_max_image Z D Zne
      have b := bal x hx
      have p := test x hx m (fun _ h => h)
      have q := test x hx (-m) (fun j h => by simp [h])
      rw [Pi.neg_apply] at q
      have := hi _ (closed x hx)
      omega
  · intro K _ W e
    constructor
    · intro h
      let E : FreeAlgebra K (Fin 2) ≃ₐ[K] MonoidAlgebra K (FreeMonoid (Fin 2)) :=
        FreeAlgebra.equivMonoidAlgebraFreeMonoid
      let U := E W
      let a := FreeMonoid.of (0 : Fin 2)
      have he : E e = MonoidAlgebra.single a 1 := by
        change FreeAlgebra.lift K (fun i : Fin 2 => MonoidAlgebra.of K _ (FreeMonoid.of i))
          (FreeAlgebra.ι K 0) = _
        rw [FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply]
      -- Compare the two products with a power as long as the chosen word.
      have words (w : FreeMonoid (Fin 2)) (hw : w ∈ U.coeff.support) :
          w = a ^ w.toList.length := by
        let n := w.toList.length
        have cm : Commute e W := h
        have H := congrArg (fun u => E u) (cm.pow_left n).eq
        simp only [map_mul,map_pow,he,MonoidAlgebra.single_pow,one_pow] at H
        have hw' : a^n * w ∈ (MonoidAlgebra.single (a^n) 1 * U).coeff.support := by
          rw [MonoidAlgebra.support_coeff_single_mul_eq_image U
            (fun y => by rw [one_mul]) (.all _)]
          exact Finset.mem_image.mpr ⟨w,hw,rfl⟩
        change MonoidAlgebra.single (a^n) 1 * U = U * MonoidAlgebra.single (a^n) 1 at H
        rw [H] at hw'
        obtain ⟨v,_,hv⟩ := Finset.mem_image.mp
          (MonoidAlgebra.support_coeff_mul_single_subset U 1 (a^n) hw')
        have hl : (a^n).toList.length = n := by
          suffices ∀ k : ℕ, (a^k).toList.length = k from this _
          intro k
          induction k with
          | zero => simp
          | succ j ih => rw [pow_succ, FreeMonoid.toList_mul, List.length_append, ih]; rfl
        have heq := congrArg FreeMonoid.toList hv
        simp only [FreeMonoid.toList_mul] at heq
        have hvlen : v.toList.length = n := by
          have l := congrArg List.length heq
          rw [List.length_append, List.length_append,hl] at l
          dsimp only [n] at *
          omega
        have ed := congrArg (List.drop n) heq
        rw [List.drop_left' hvlen, List.drop_left' hl] at ed
        exact FreeMonoid.toListEquiv.injective ed.symm
      refine ⟨∑ w ∈ U.coeff.support, C (U.coeff w) * X^w.toList.length, ?_⟩
      apply E.injective
      rw [map_sum, map_sum]
      calc
        E W = ∑ w ∈ U.coeff.support, MonoidAlgebra.single w (U.coeff w) :=
          (MonoidAlgebra.sum_coeff_single U).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, he,
            MonoidAlgebra.single_pow, one_pow, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, ← words w hw]
    · rintro ⟨p,rfl⟩
      have t : (X : Polynomial K) * p = p * X := mul_comm _ _
      simpa only [map_mul,aeval_X] using congrArg (aeval e) t
