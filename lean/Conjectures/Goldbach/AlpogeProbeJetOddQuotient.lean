import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetOddQuotient : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ P : Polynomial ℚ, ∃ Q : Polynomial ℚ,
      P-P.comp r = (X-r)*Q.comp U) := by
  intro N X r U P
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ) (n : ℕ), (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := fun s f n => map_sum (Polynomial.lcoeff ℚ n) f s
  have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ) (q : Polynomial ℚ),
      (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
    intro s f q
    exact map_sum (Polynomial.compRingHom q) f s
  set sh : Polynomial ℚ := X + Polynomial.C (N / 2)
  set sh' : Polynomial ℚ := X - Polynomial.C (N / 2)
  set D : Polynomial ℚ := P - P.comp r
  set T : Polynomial ℚ := D.comp sh
  have hsh_inv : sh.comp sh' = X := by
    dsimp [sh, sh', X]
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    ring
  have hr_inv : r.comp r = X := by
    dsimp [r, X]
    rw [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    ring
  have hD_odd : D.comp r = -D := by
    dsimp [D]
    rw [Polynomial.sub_comp, Polynomial.comp_assoc, hr_inv, Polynomial.comp_X]
    ring
  have hr_sh : r.comp sh = sh.comp (-X) := by
    dsimp [r, sh, X]
    rw [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
        Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have h2 : Polynomial.C N = Polynomial.C (N / 2) + Polynomial.C (N / 2) := by
      rw [← map_add]; congr 1; ring
    rw [h2]; ring
  have hT_odd : T.comp (-X) = -T := by
    dsimp [T]
    rw [Polynomial.comp_assoc, ← hr_sh, ← Polynomial.comp_assoc, hD_odd, Polynomial.neg_comp]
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
  have hT_even_zero : ∀ k : ℕ, T.coeff (2 * k) = 0 := by
    intro k
    have h1 := congrArg (fun F : Polynomial ℚ => F.coeff (2 * k)) hT_odd
    rw [hcomp_neg_coeff, Polynomial.coeff_neg, pow_mul] at h1
    norm_num at h1
    linarith
  set S : Polynomial ℚ := ∑ j ∈ Finset.range (T.natDegree + 1), Polynomial.C (T.coeff (2 * j + 1) / 2) * X ^ j
  have hS_comp : (2 * X) * S.comp (X ^ 2) = T := by
    ext n
    dsimp [S]
    rw [hsum_comp, Finset.mul_sum, hsum_coeff]
    have hterm : ∀ j : ℕ, ((2 * X) * ((Polynomial.C (T.coeff (2 * j + 1) / 2) * X ^ j).comp (X ^ 2))).coeff n =
        if 2 * j + 1 = n then T.coeff n else 0 := by
      intro j
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul]
      have hrew : (2 * X) * (Polynomial.C (T.coeff (2 * j + 1) / 2) * X ^ (2 * j)) =
          Polynomial.C (T.coeff (2 * j + 1)) * X ^ (2 * j + 1) := by
        have h2c : (2 : Polynomial ℚ) = Polynomial.C (2 : ℚ) := (map_ofNat Polynomial.C 2).symm
        rw [h2c, pow_succ]
        have hmul : Polynomial.C (2 : ℚ) * Polynomial.C (T.coeff (2 * j + 1) / 2) = Polynomial.C (T.coeff (2 * j + 1)) := by
          rw [← map_mul]; congr 1; ring
        calc Polynomial.C 2 * X * (Polynomial.C (T.coeff (2 * j + 1) / 2) * X ^ (2 * j))
            = (Polynomial.C 2 * Polynomial.C (T.coeff (2 * j + 1) / 2)) * (X ^ (2 * j) * X) := by ring
          _ = Polynomial.C (T.coeff (2 * j + 1)) * (X ^ (2 * j) * X) := by rw [hmul]
      rw [hrew, Polynomial.coeff_C_mul_X_pow]
      by_cases h : 2 * j + 1 = n
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hterm]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [hT_even_zero k]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : 2 * j + 1 ≠ 2 * k := by omega
      simp [hne]
    · have hsum : ∑ j ∈ Finset.range (T.natDegree + 1), (if 2 * j + 1 = 2 * k + 1 then T.coeff (2 * k + 1) else 0) =
          if k ∈ Finset.range (T.natDegree + 1) then T.coeff (2 * k + 1) else 0 := by
        rw [← Finset.sum_ite_eq' (Finset.range (T.natDegree + 1)) k (fun _ => T.coeff (2 * k + 1))]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j = k
        · simp [hjk]
        · have h2 : 2 * j + 1 ≠ 2 * k + 1 := by omega
          simp [hjk, h2]
      rw [hsum]
      split_ifs with hk
      · rfl
      · simp only [Finset.mem_range, not_lt] at hk
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  set Q : Polynomial ℚ := S.comp (Polynomial.C (N ^ 2 / 4) - X)
  have hU_eq : Polynomial.C (N ^ 2 / 4) - U = sh' ^ 2 := by
    dsimp [U, r, sh', X]
    have h1 : Polynomial.C (N ^ 2 / 4 : ℚ) = Polynomial.C (N / 2) * Polynomial.C (N / 2) := by
      rw [← map_mul]; congr 1; ring
    have h2 : Polynomial.C N = Polynomial.C (N / 2) + Polynomial.C (N / 2) := by
      rw [← map_add]; congr 1; ring
    rw [h1, h2]; ring
  have h2sh' : (2 * X).comp sh' = X - r := by
    dsimp [r, sh', X]
    rw [Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]
    have h2 : Polynomial.C N = Polynomial.C (N / 2) + Polynomial.C (N / 2) := by
      rw [← map_add]; congr 1; ring
    rw [h2]; ring
  refine ⟨Q, ?_⟩
  have hres := congrArg (fun F : Polynomial ℚ => F.comp sh') hS_comp
  rw [Polynomial.mul_comp, h2sh', Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
      ← hU_eq] at hres
  dsimp [T] at hres
  rw [Polynomial.comp_assoc, hsh_inv, Polynomial.comp_X] at hres
  change D = (X - r) * Q.comp U
  rw [← hres]
  dsimp [Q]
  rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
