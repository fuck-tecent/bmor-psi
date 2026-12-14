import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetInvariantDescent : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ P : Polynomial ℚ, P.comp r = P → ∃ Q : Polynomial ℚ, P = Q.comp U ∧ 2*Q.natDegree ≤ P.natDegree) := by
  intro N X r U P hP
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ) (n : ℕ), (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := fun s f n => map_sum (Polynomial.lcoeff ℚ n) f s
  have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ) (q : Polynomial ℚ),
      (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
    intro s f q
    exact map_sum (Polynomial.compRingHom q) f s
  set sh : Polynomial ℚ := X + Polynomial.C (N / 2)
  set sh' : Polynomial ℚ := X - Polynomial.C (N / 2)
  set T : Polynomial ℚ := P.comp sh
  have hsh_inv : sh.comp sh' = X := by
    dsimp [sh, sh', X]
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    ring
  have hr_sh : r.comp sh = sh.comp (-X) := by
    dsimp [r, sh, X]
    rw [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
        Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have h2 : Polynomial.C N = Polynomial.C (N / 2) + Polynomial.C (N / 2) := by
      rw [← map_add]; congr 1; ring
    rw [h2]; ring
  have hT_even : T.comp (-X) = T := by
    dsimp [T]
    rw [Polynomial.comp_assoc, ← hr_sh, ← Polynomial.comp_assoc, hP]
  have hcomp_neg_coeff : ∀ (F : Polynomial ℚ) (n : ℕ), (F.comp (-X)).coeff n = (-1 : ℚ) ^ n * F.coeff n := by
    intro F n
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow F]
    rw [hsum_comp, hsum_coeff]
    have hterm : ∀ i : ℕ, ((Polynomial.C (F.coeff i) * X ^ i).comp (-X)).coeff n =
        if i = n then (-1 : ℚ) ^ n * F.coeff n else 0 := by
      intro i
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      have hneg : (-X : Polynomial ℚ) ^ i = Polynomial.C ((-1 : ℚ) ^ i) * X ^ i := by
        rw [neg_eq_neg_one_mul, mul_pow]; simp
      rw [hneg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases h : i = n
      · subst h; simp [mul_comm]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · have hgt : F.natDegree < n := by
        simp only [Finset.mem_range, not_lt] at hn; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  have hT_odd : ∀ n : ℕ, n % 2 = 1 → T.coeff n = 0 := by
    intro n hn
    have h1 := congrArg (fun F : Polynomial ℚ => F.coeff n) hT_even
    rw [hcomp_neg_coeff] at h1
    have hneg1 : (-1 : ℚ) ^ n = -1 := by
      rw [show n = 2 * (n / 2) + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hneg1] at h1
    linarith
  set S : Polynomial ℚ := ∑ j ∈ Finset.range (T.natDegree / 2 + 1), Polynomial.C (T.coeff (2 * j)) * X ^ j
  have hS_comp : S.comp (X ^ 2) = T := by
    ext n
    dsimp [S]
    rw [hsum_comp, hsum_coeff]
    have hterm : ∀ j : ℕ, ((Polynomial.C (T.coeff (2 * j)) * X ^ j).comp (X ^ 2)).coeff n =
        if 2 * j = n then T.coeff n else 0 := by
      intro j
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases h : 2 * j = n
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hterm]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hsum : ∑ j ∈ Finset.range (T.natDegree / 2 + 1), (if 2 * j = 2 * k then T.coeff (2 * k) else 0) =
          if k ∈ Finset.range (T.natDegree / 2 + 1) then T.coeff (2 * k) else 0 := by
        rw [← Finset.sum_ite_eq' (Finset.range (T.natDegree / 2 + 1)) k (fun _ => T.coeff (2 * k))]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j = k
        · simp [hjk]
        · have h2 : 2 * j ≠ 2 * k := by omega
          simp [hjk, h2]
      rw [hsum]
      split_ifs with hk
      · rfl
      · simp only [Finset.mem_range, not_lt] at hk
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [hT_odd (2 * k + 1) (by omega)]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : 2 * j ≠ 2 * k + 1 := by omega
      simp [hne]
  set Q : Polynomial ℚ := S.comp (Polynomial.C (N ^ 2 / 4) - X)
  have hU_eq : Polynomial.C (N ^ 2 / 4) - U = sh' ^ 2 := by
    dsimp [U, r, sh', X]
    have h1 : Polynomial.C (N ^ 2 / 4 : ℚ) = Polynomial.C (N / 2) * Polynomial.C (N / 2) := by
      rw [← map_mul]; congr 1; ring
    have h2 : Polynomial.C N = Polynomial.C (N / 2) + Polynomial.C (N / 2) := by
      rw [← map_add]; congr 1; ring
    rw [h1, h2]; ring
  have hsq : sh' ^ 2 = (X ^ 2).comp sh' := by
    rw [Polynomial.pow_comp, Polynomial.X_comp]
  refine ⟨Q, ?_, ?_⟩
  · dsimp [Q]
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
        hU_eq, hsq, ← Polynomial.comp_assoc, hS_comp]
    dsimp [T]
    rw [Polynomial.comp_assoc, hsh_inv, Polynomial.comp_X]
  · have hdeg_sh : sh.natDegree ≤ 1 := by
      dsimp [sh, X]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    have hdeg_T : T.natDegree ≤ P.natDegree := by
      calc T.natDegree ≤ P.natDegree * sh.natDegree := Polynomial.natDegree_comp_le
        _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hdeg_sh
        _ = P.natDegree := mul_one _
    have hdeg_S : S.natDegree ≤ T.natDegree / 2 := by
      dsimp [S]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      calc (Polynomial.C (T.coeff (2 * j)) * X ^ j).natDegree
          ≤ (Polynomial.C (T.coeff (2 * j))).natDegree + (X ^ j).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + j := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ ≤ T.natDegree / 2 := by omega
    have hdeg_lin : (Polynomial.C (N ^ 2 / 4) - X).natDegree ≤ 1 := by
      dsimp [X]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    have hdeg_Q : Q.natDegree ≤ S.natDegree := by
      calc Q.natDegree ≤ S.natDegree * (Polynomial.C (N ^ 2 / 4) - X).natDegree := Polynomial.natDegree_comp_le
        _ ≤ S.natDegree * 1 := Nat.mul_le_mul_left _ hdeg_lin
        _ = S.natDegree := mul_one _
    omega
