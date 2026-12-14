import Mathlib.Algebra.Polynomial.Derivative

theorem Conjectures.Goldbach.Ff17RootComplement : (by
  classical
  exact
    ∀ (K : Type) [Field K] (d : ℕ) (x : Fin d → K),
    let D := fun I : Finset (Fin d) =>
      ∏ i ∈ I, ∏ j ∈ I.filter (fun j => j < i), (x i - x j)^2
    Function.Injective x →
    let P : Polynomial K := ∏ i : Fin d, (Polynomial.X - Polynomial.C (x i))
    ∀ I : Finset (Fin d),
      D I / (∏ i ∈ I, P.derivative.eval (x i)^2) = D Iᶜ / D Finset.univ) := by
  classical
  intro K inst d x D hx P I
  let f := fun i j : Fin d => if j < i then (x i - x j)^2 else 1
  let T := fun A B : Finset (Fin d) => ∏ i ∈ A, ∏ j ∈ B, f i j
  have diag (A) : D A = T A A := by
    simp only [D, T, f, Finset.prod_filter]
  have nz (A B) : T A B ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    dsimp [f]
    split
    · next h => exact pow_ne_zero _ (sub_ne_zero.mpr (hx.ne h.ne'))
    · exact one_ne_zero
  have der (i : Fin d) : P.derivative.eval (x i)^2 =
      ∏ j : Fin d, f i j * f j i := by
    have hp : P = (Polynomial.X - Polynomial.C (x i)) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x j)) :=
      (Finset.mul_prod_erase _ (fun j => Polynomial.X - Polynomial.C (x j))
        (Finset.mem_univ i)).symm
    rw [hp, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, add_zero, Polynomial.eval_prod, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => f i j * f j i) (Finset.mem_univ i)]
    have hii : f i i = 1 := by simp [f]
    rw [hii, one_mul, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
    · simp [f, h, h.not_gt]
    · simp only [f, ite_eq_right h.not_gt, ite_eq_left h, one_mul]
      rw [← neg_sub (x j) (x i), neg_sq]
  have den : (∏ i ∈ I, P.derivative.eval (x i)^2) =
      T I Finset.univ * T Finset.univ I := by
    simp_rw [der, Finset.prod_mul_distrib]
    exact congrArg (_ * ·) Finset.prod_comm
  have row (A) : T Finset.univ A = T I A * T Iᶜ A :=
    (Finset.prod_mul_prod_compl I _).symm
  have col (A) : T A Finset.univ = T A I * T A Iᶜ := by
    unfold T
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (Finset.prod_mul_prod_compl I _).symm
  rw [den, diag, diag, diag, div_eq_div_iff (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _),
    row Finset.univ, row I, col Iᶜ]
  ac_rfl

