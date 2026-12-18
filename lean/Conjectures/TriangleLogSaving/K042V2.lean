import Mathlib

open scoped BigOperators Matrix ComplexOrder

private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, norm_mul]
  have hnorm_b : ‖Complex.exp (Complex.I * (b : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I b
  rw [hnorm_b, one_mul]
  set θ : ℝ := a - b
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        (2 * Real.sin (θ / 2)) ^ 2 := by
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have h2 : |2 * Real.sin (θ / 2)| ≤ |θ| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hdiv : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    nlinarith [sq_abs (2 * Real.sin (θ / 2)), sq_abs θ, abs_nonneg (2 * Real.sin (θ / 2)), abs_nonneg θ]
  nlinarith [sq_abs θ, norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)) - 1), abs_nonneg θ]

private lemma exp_sub_one_sub_le_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u - 1 - u ≤ u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 : Real.exp u - (1 + u) ≤ |Real.exp u - (1 + u)| := le_abs_self _
  have h2 : |u| ^ 2 = u ^ 2 := sq_abs u
  nlinarith

private lemma det_one_add_diag_mul {n : ℕ} (z : Fin n → ℂ) (K : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.det (1 + Matrix.diagonal z * K) =
      ∑ A : Finset (Fin n), (∏ i ∈ A, z i) * Matrix.det (fun i j : A => K i.val j.val) := by
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (1 + Matrix.diagonal z * K) (σ i) i =
      ∑ A : Finset (Fin n),
        (∏ i ∈ Aᶜ, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) *
        (∏ i ∈ A, (Matrix.diagonal z * K) (σ i) i) := by
    intro σ
    have hadd : ∀ i : Fin n, (1 + Matrix.diagonal z * K) (σ i) i =
        (Matrix.diagonal z * K) (σ i) i + (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i := by
      intro i
      rw [Matrix.add_apply, add_comm]
    simp_rw [hadd]
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext A; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_comm, ← Finset.compl_eq_univ_sdiff]
  simp_rw [hprod]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hzero : ∀ σ : Equiv.Perm (Fin n),
      (∏ i ∈ Aᶜ, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) =
      if ∀ i, i ∉ A → σ i = i then 1 else 0 := by
    intro σ
    by_cases hfix : ∀ i, i ∉ A → σ i = i
    · rw [if_pos hfix]
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' : i ∉ A := Finset.mem_compl.mp hi
      rw [hfix i hi', Matrix.one_apply_eq]
    · rw [if_neg hfix]
      push_neg at hfix
      rcases hfix with ⟨i, hi, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_compl.mpr hi) ?_
      exact Matrix.one_apply_ne hne
  have hite : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ((if ∀ i, i ∉ A → σ i = i then (1 : ℂ) else 0) *
        ∏ i ∈ A, (Matrix.diagonal z * K) (σ i) i) =
      if ∀ i, i ∉ A → σ i = i then
        Equiv.Perm.sign σ • ∏ i ∈ A, (Matrix.diagonal z * K) (σ i) i
      else 0 := by
    intro σ
    split_ifs <;> simp
  simp_rw [hzero, hite]
  rw [← Finset.sum_filter]
  have hdetA : Matrix.det (fun i j : A => K i.val j.val) =
      ∑ τ : Equiv.Perm A, Equiv.Perm.sign τ • ∏ i : A, K (τ i).val i.val :=
    Matrix.det_apply _
  rw [hdetA, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun (τ : Equiv.Perm A) _ => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
  · intro τ₁ _ τ₂ _ h
    exact Equiv.Perm.ofSubtype_injective h
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hmem : ∀ x : Fin n, σ x ∈ A ↔ x ∈ A := by
      intro x
      constructor
      · intro hx
        by_contra hxn
        have := hσ.2 x hxn
        rw [this] at hx
        exact hxn hx
      · intro hx
        by_contra hxn
        have := hσ.2 (σ x) hxn
        have := σ.injective this
        rw [this] at hxn
        exact hxn hx
    refine ⟨Equiv.Perm.subtypePerm σ hmem, Finset.mem_univ _, ?_⟩
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ A
    · exact Equiv.Perm.ofSubtype_apply_of_mem _ hx
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, hσ.2 x hx]
  · intro τ _
    rw [Equiv.Perm.sign_ofSubtype]
    have hdiag : ∏ i ∈ A, (Matrix.diagonal z * K) (Equiv.Perm.ofSubtype τ i) i =
        (∏ i ∈ A, z i) * ∏ i : A, K (τ i).val i.val := by
      have hstep : ∏ i ∈ A, (Matrix.diagonal z * K) (Equiv.Perm.ofSubtype τ i) i =
          ∏ i : A, (z (τ i).val * K (τ i).val i.val) := by
        rw [← Finset.prod_attach A]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Matrix.diagonal_mul, Equiv.Perm.ofSubtype_apply_of_mem τ i.2]
      rw [hstep, Finset.prod_mul_distrib]
      congr 1
      have hperm : ∏ i : A, z (τ i).val = ∏ i : A, z i.val :=
        Fintype.prod_equiv τ (fun i => z (τ i).val) (fun i => z i.val) (fun _ => rfl)
      rw [hperm]
      exact Finset.prod_coe_sort A z
    rw [hdiag, mul_smul_comm]

private lemma dpp_mgf_eq_det {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ)
    (p : Finset (Fin M) → ℝ)
    (hdpp : ∀ A : Finset (Fin M),
      (((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => A ⊆ S), p S) : ℝ) : ℂ) =
      Matrix.det (fun i j : A => K i.val j.val))
    (z : Fin M → ℂ) :
    (∑ S : Finset (Fin M), (p S : ℂ) * ∏ i ∈ S, (1 + z i)) =
      Matrix.det (1 + Matrix.diagonal z * K) := by
  rw [det_one_add_diag_mul]
  have h1 : ∀ S : Finset (Fin M),
      (p S : ℂ) * ∏ i ∈ S, (1 + z i) =
      ∑ A ∈ S.powerset, (p S : ℂ) * ∏ i ∈ A, z i := by
    intro S
    rw [Finset.prod_one_add, Finset.mul_sum]
  simp_rw [h1]
  have h2 : ∑ S : Finset (Fin M), ∑ A ∈ S.powerset, (p S : ℂ) * ∏ i ∈ A, z i =
      ∑ S : Finset (Fin M), ∑ A : Finset (Fin M),
        if A ⊆ S then (p S : ℂ) * ∏ i ∈ A, z i else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext A
    simp [Finset.mem_powerset]
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm, ← hdpp A]
  simp

private lemma det_one_add_diag_mul_le_exp {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ)
    (hK_herm : K.IsHermitian)
    (hK_psd : K.PosSemidef)
    (hK_le_one : (1 - K).PosSemidef)
    (w : Fin M → ℝ) :
    (Matrix.det (1 + Matrix.diagonal (fun i => ((Real.exp (w i) - 1 : ℝ) : ℂ)) * K)).re ≤
      Real.exp (∑ i : Fin M, (Real.exp (w i) - 1) * (K i i).re) := by
  set z : Fin M → ℂ := fun i => ((Real.exp (w i) - 1 : ℝ) : ℂ)
  set U : Matrix (Fin M) (Fin M) ℂ := (hK_herm.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  have hU_mul : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hK_herm.eigenvectorUnitary.2
    exact this
  set S : Matrix (Fin M) (Fin M) ℂ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hK_herm.eigenvalues i) : ℂ)) * Uᴴ
  have hS_sq : S * S = K := by
    calc S * S
        = U * Matrix.diagonal (fun i => (Real.sqrt (hK_herm.eigenvalues i) : ℂ)) *
            (Uᴴ * U) * Matrix.diagonal (fun i => (Real.sqrt (hK_herm.eigenvalues i) : ℂ)) * Uᴴ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hK_herm.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hK_herm.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [hU_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hK_herm.eigenvalues) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hK_psd.eigenvalues_nonneg i)]
            rfl
          · simp [hij]
      _ = K := by
          have hspec := hK_herm.spectral_theorem
          simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hspec.symm
  have hS_herm : S.IsHermitian := by
    change Sᴴ = S
    have hstar : (star fun i : Fin M => (Real.sqrt (hK_herm.eigenvalues i) : ℂ)) =
        (fun i : Fin M => (Real.sqrt (hK_herm.eigenvalues i) : ℂ)) := by
      funext i; simp
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, hstar, Matrix.mul_assoc]
  set H : Matrix (Fin M) (Fin M) ℂ := 1 + S * Matrix.diagonal z * S
  have hdet_eq : Matrix.det (1 + Matrix.diagonal z * K) = Matrix.det H := by
    calc Matrix.det (1 + Matrix.diagonal z * K)
        = Matrix.det (1 + (Matrix.diagonal z * S) * S) := by rw [← hS_sq, ← Matrix.mul_assoc]
      _ = Matrix.det (1 + S * (Matrix.diagonal z * S)) := Matrix.det_one_add_mul_comm _ _
      _ = Matrix.det H := by simp only [H, Matrix.mul_assoc]
  have hH_herm : H.IsHermitian := by
    change Hᴴ = H
    have hstar : star z = z := by
      funext i
      simp only [Pi.star_apply, z, Complex.star_def, Complex.conj_ofReal]
    simp only [H, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      hS_herm.eq, Matrix.diagonal_conjTranspose, hstar, Matrix.mul_assoc]
  have hH_psd : H.PosSemidef := by
    have hD_psd : (Matrix.diagonal (fun i => (Real.exp (w i) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast le_of_lt (Real.exp_pos (w i))
    have hSDS : (S * Matrix.diagonal (fun i => (Real.exp (w i) : ℂ)) * S).PosSemidef := by
      have := hD_psd.conjTranspose_mul_mul_same S
      rwa [hS_herm.eq] at this
    have hH_eq : H = (1 - K) + S * Matrix.diagonal (fun i => (Real.exp (w i) : ℂ)) * S := by
      have hdiag_split : Matrix.diagonal z =
          Matrix.diagonal (fun i => (Real.exp (w i) : ℂ)) - 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [z]
        · simp [hij]
      simp only [H, hdiag_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS_sq]
      abel
    rw [hH_eq]
    exact hK_le_one.add hSDS
  rw [hdet_eq, hH_herm.det_eq_prod_eigenvalues]
  have hprod_re : (∏ i : Fin M, (hH_herm.eigenvalues i : ℂ)).re =
      ∏ i : Fin M, hH_herm.eigenvalues i := by
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  change (∏ i : Fin M, (hH_herm.eigenvalues i : ℂ)).re ≤ _
  rw [hprod_re]
  have heig_nonneg : ∀ i : Fin M, 0 ≤ hH_herm.eigenvalues i := fun i => hH_psd.eigenvalues_nonneg i
  have hle_exp : ∏ i : Fin M, hH_herm.eigenvalues i ≤
      ∏ i : Fin M, Real.exp (hH_herm.eigenvalues i - 1) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin M)) (by simp) fun a s ha ih => ?_
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (hH_herm.eigenvalues a - 1)]) ih
      (Finset.prod_nonneg fun i _ => heig_nonneg i) (le_of_lt (Real.exp_pos _))
  calc ∏ i : Fin M, hH_herm.eigenvalues i
      ≤ ∏ i : Fin M, Real.exp (hH_herm.eigenvalues i - 1) := hle_exp
    _ = Real.exp (∑ i : Fin M, (hH_herm.eigenvalues i - 1)) := by rw [← Real.exp_sum]
    _ = Real.exp (∑ i : Fin M, (Real.exp (w i) - 1) * (K i i).re) := by
        congr 1
        have htr_H : (Matrix.trace H).re = ∑ i : Fin M, hH_herm.eigenvalues i := by
          rw [hH_herm.trace_eq_sum_eigenvalues]
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Complex.ofReal_re (hH_herm.eigenvalues i)
        have htr_H2 : Matrix.trace H = (M : ℂ) + ∑ i : Fin M, z i * K i i := by
          simp only [H, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]
          congr 1
          calc Matrix.trace (S * Matrix.diagonal z * S)
              = Matrix.trace (S * (Matrix.diagonal z * S)) := by rw [Matrix.mul_assoc]
            _ = Matrix.trace (Matrix.diagonal z * S * S) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace (Matrix.diagonal z * (S * S)) := by rw [Matrix.mul_assoc]
            _ = Matrix.trace (Matrix.diagonal z * K) := by rw [hS_sq]
            _ = ∑ i : Fin M, z i * K i i := by
                simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
        have htr_re : (Matrix.trace H).re =
            (M : ℝ) + ∑ i : Fin M, (Real.exp (w i) - 1) * (K i i).re := by
          rw [htr_H2]
          simp only [Complex.add_re, Complex.natCast_re, Complex.re_sum, z,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hsum_sub : ∑ i : Fin M, (hH_herm.eigenvalues i - 1) =
            (∑ i : Fin M, hH_herm.eigenvalues i) - (M : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith

private lemma dpp_tail_bound {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin M → ℝ) (p : Finset (Fin M) → ℝ)
    (hK_herm : K.IsHermitian)
    (hK_psd : K.PosSemidef)
    (hK_le_one : (1 - K).PosSemidef)
    (hK_diag : ∀ i, K i i = (ρ i : ℂ))
    (hp_nonneg : ∀ S, 0 ≤ p S)
    (hdpp : ∀ A : Finset (Fin M),
      (((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => A ⊆ S), p S) : ℝ) : ℂ) =
      Matrix.det (fun i j : A => K i.val j.val))
    (a : Fin M → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (u : ℝ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
      u < ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i), p S) ≤
      Real.exp (-t * u + t ^ 2 * (M : ℝ)) := by
  have hρ_le : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1 := by
    intro i
    have h1 := hK_psd.diag_nonneg (i := i)
    have h2 := hK_le_one.diag_nonneg (i := i)
    rw [hK_diag i] at h1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, hK_diag i] at h2
    have h1' : (0 : ℝ) ≤ ρ i := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ 1 - ρ i := by
      have : ((1 - ρ i : ℝ) : ℂ) = 1 - (ρ i : ℂ) := by push_cast; rfl
      rw [← this] at h2
      exact_mod_cast h2
    exact ⟨h1', by linarith⟩
  have hmarkov :
      Real.exp (t * u) *
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
          u < ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i), p S) ≤
      ∑ S : Finset (Fin M),
        p S * Real.exp (t * ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i) := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
            u < ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i),
            Real.exp (t * u) * p S
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
            u < ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i),
            p S * Real.exp (t * ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i) := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [Finset.mem_filter] at hS
          rw [mul_comm (Real.exp (t * u)) (p S)]
          refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg S)
          exact Real.exp_le_exp.mpr (by nlinarith [hS.2])
      _ ≤ ∑ S : Finset (Fin M),
            p S * Real.exp (t * ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun S => ?_
          exact mul_nonneg (hp_nonneg S) (le_of_lt (Real.exp_pos _))
  have hmgf_rewrite :
      (∑ S : Finset (Fin M),
        p S * Real.exp (t * ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i)) =
      Real.exp (-t * ∑ i : Fin M, ρ i * a i) *
        (∑ S : Finset (Fin M), p S * ∏ i ∈ S, Real.exp (t * a i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc]
    congr 1
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    have hsplit : ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i =
        (∑ i ∈ S, a i) - ∑ i : Fin M, ρ i * a i := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp [Finset.sum_ite_mem]
    rw [hsplit, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hneg : -(t * ∑ i : Fin M, ρ i * a i) = -(∑ i : Fin M, t * (ρ i * a i)) := by
      rw [Finset.mul_sum]
    linarith
  have hmgf_det :
      (∑ S : Finset (Fin M), p S * ∏ i ∈ S, Real.exp (t * a i)) ≤
      Real.exp (∑ i : Fin M, (Real.exp (t * a i) - 1) * ρ i) := by
    have hre : (∑ S : Finset (Fin M), p S * ∏ i ∈ S, Real.exp (t * a i)) =
        (∑ S : Finset (Fin M), (p S : ℂ) *
          ∏ i ∈ S, (1 + ((Real.exp (t * a i) - 1 : ℝ) : ℂ))).re := by
      have hterm : ∀ S : Finset (Fin M),
          (p S : ℂ) * ∏ i ∈ S, (1 + ((Real.exp (t * a i) - 1 : ℝ) : ℂ)) =
          ((p S * ∏ i ∈ S, Real.exp (t * a i) : ℝ) : ℂ) := by
        intro S
        push_cast
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        ring
      simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hre, dpp_mgf_eq_det K p hdpp]
    have hle := det_one_add_diag_mul_le_exp K hK_herm hK_psd hK_le_one (fun i => t * a i)
    have hdiag_re : ∀ i : Fin M, (K i i).re = ρ i := by
      intro i
      rw [hK_diag i, Complex.ofReal_re]
    simp_rw [hdiag_re] at hle
    exact hle
  have hcomb :
      Real.exp (t * u) *
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
          u < ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i), p S) ≤
      Real.exp (t ^ 2 * (M : ℝ)) := by
    calc Real.exp (t * u) * _
        ≤ Real.exp (-t * ∑ i : Fin M, ρ i * a i) *
            (∑ S : Finset (Fin M), p S * ∏ i ∈ S, Real.exp (t * a i)) := by
          rw [← hmgf_rewrite]; exact hmarkov
      _ ≤ Real.exp (-t * ∑ i : Fin M, ρ i * a i) *
            Real.exp (∑ i : Fin M, (Real.exp (t * a i) - 1) * ρ i) := by
          exact mul_le_mul_of_nonneg_left hmgf_det (le_of_lt (Real.exp_pos _))
      _ = Real.exp (∑ i : Fin M, (Real.exp (t * a i) - 1 - t * a i) * ρ i) := by
          rw [← Real.exp_add]
          congr 1
          rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ Real.exp (t ^ 2 * (M : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsum_le : ∑ i : Fin M, (Real.exp (t * a i) - 1 - t * a i) * ρ i ≤
              ∑ _i : Fin M, t ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hta : |t * a i| ≤ 1 := by
              rw [abs_mul, abs_of_pos ht0]
              nlinarith [ha i, abs_nonneg (a i)]
            have hexp := exp_sub_one_sub_le_sq hta
            have hta_sq : (t * a i) ^ 2 ≤ t ^ 2 := by
              have : (a i) ^ 2 ≤ 1 := by nlinarith [sq_abs (a i), ha i, abs_nonneg (a i)]
              nlinarith [sq_nonneg t]
            have hρi := hρ_le i
            nlinarith [hρi.1, hρi.2]
          have hconst : (∑ _i : Fin M, t ^ 2) = t ^ 2 * (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          linarith
  have hexp_pos : 0 < Real.exp (t * u) := Real.exp_pos _
  have hfin : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
      u < ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i), p S) ≤
      Real.exp (-t * u) * Real.exp (t ^ 2 * (M : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (-t * u)))
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hzero : -t * u + t * u = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at hmul
    exact hmul
  rw [← Real.exp_add] at hfin
  exact hfin

theorem Conjectures.TriangleLogSaving.K042V2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let first := ⌈10*L/(2*Real.pi)-1/8⌉₊
let last := ⌊Real.sqrt X/(2*Real.pi)-1/8⌋₊
let M := last+1-first
let γ : Fin M → ℝ := fun i => 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/L
let ρ : Fin M → ℝ := fun i => Real.log (γ i/(2*Real.pi))/L
∀ (K : Matrix (Fin M) (Fin M) ℂ) (p : Finset (Fin M) → ℝ),
 (∀ i j, K i j = star (K j i)) →
 (∀ x : Fin M → ℂ,
   let q := (∑ i, ∑ j, star (x i)*K i j*x j).re
   0 ≤ q ∧ q ≤ ∑ i, ‖x i‖^2) → (∀ i, K i i = (ρ i:ℂ)) →
 (∀ S, 0 ≤ p S) → (∑ S, p S) = 1 →
 (∀ A : Finset (Fin M),
  (((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => A ⊆ S), p S):ℝ):ℂ) =
  Matrix.det (fun i j : A => K i.val j.val)) →
let bad : Finset (Fin M) → Prop := fun S =>
 ∃ y ∈ Set.Icc (0:ℝ) (2*L), C*Real.sqrt (Real.sqrt X*Real.log N) <
  ‖∑ i, (((if i ∈ S then 1 else 0)-ρ i:ℝ):ℂ)*e (γ i*y)‖
letI : DecidablePred bad := Classical.decPred _
(∑ S ∈ Finset.univ.filter bad, p S) ≤ 1/(N:ℝ)^2) := by
  intro e
  refine ⟨64, by norm_num, fun N hN => ?_⟩
  intro X L first last M γ ρ K p hKherm hKquad hKdiag hp_nonneg _hp_sum hdpp bad
  have hN_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hX_ge : (8 : ℝ) ≤ X := by simp only [X]; linarith
  have hX_pos : 0 < X := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hsqrtX_ge2 : (2 : ℝ) ≤ Real.sqrt X := by
    have : (4 : ℝ) ≤ X := by linarith
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt this
  have hsqrtX_pos : 0 < Real.sqrt X := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
  have hlogN_le : Real.log (N : ℝ) ≤ 3 * Real.sqrt X := by
    have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
    have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      rw [Real.log_sqrt (by linarith)]
      ring
    have h3 : Real.sqrt (N : ℝ) = Real.sqrt 2 * Real.sqrt X := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      simp only [X]; ring
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith
  have hM_le_sqrtX : (M : ℝ) ≤ Real.sqrt X := by
    have hM_le : M ≤ last + 1 := Nat.sub_le _ _
    have hlast_le : (last : ℝ) ≤ Real.sqrt X / (2 * Real.pi) - 1 / 8 := by
      have hnn : 0 ≤ Real.sqrt X / (2 * Real.pi) - 1 / 8 := by
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have : (1 / 8 : ℝ) ≤ 2 / (2 * 4) := by norm_num
        have hdiv : 2 / (2 * 4 : ℝ) ≤ Real.sqrt X / (2 * Real.pi) := by
          gcongr
        linarith
      exact Nat.floor_le hnn
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv : Real.sqrt X / (2 * Real.pi) ≤ Real.sqrt X / 6 := by
      gcongr
      linarith
    have hM_real : (M : ℝ) ≤ (last : ℝ) + 1 := by exact_mod_cast hM_le
    linarith
  have hγ_bound : ∀ i : Fin M, 0 ≤ γ i ∧ γ i ≤ Real.sqrt X / L := by
    intro i
    have hγ_nn : 0 ≤ γ i := by
      simp only [γ]
      positivity
    have hi_le : first + i.val ≤ last := by
      have hi : i.val < M := i.isLt
      omega
    have hlast_le : (last : ℝ) ≤ Real.sqrt X / (2 * Real.pi) - 1 / 8 := by
      have hnn : 0 ≤ Real.sqrt X / (2 * Real.pi) - 1 / 8 := by
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hdiv : 2 / (2 * 4 : ℝ) ≤ Real.sqrt X / (2 * Real.pi) := by gcongr
        linarith
      exact Nat.floor_le hnn
    have hcast : ((first + i.val : ℕ) : ℝ) ≤ (last : ℝ) := by exact_mod_cast hi_le
    have hnum : 2 * Real.pi * (((first + i.val : ℕ) : ℝ) + 1 / 8) ≤ Real.sqrt X := by
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      have hle : ((first + i.val : ℕ) : ℝ) + 1 / 8 ≤ Real.sqrt X / (2 * Real.pi) := by linarith
      calc 2 * Real.pi * (((first + i.val : ℕ) : ℝ) + 1 / 8)
          ≤ 2 * Real.pi * (Real.sqrt X / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hpi_pos)
        _ = Real.sqrt X := mul_div_cancel₀ _ (ne_of_gt hpi_pos)
    refine ⟨hγ_nn, ?_⟩
    simp only [γ]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hL_pos)
  have hK_herm : K.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hKherm j i]
  have hquad_eq : ∀ x : Fin M → ℂ,
      star x ⬝ᵥ K.mulVec x = ∑ i, ∑ j, star (x i) * K i j * x j := by
    intro x
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hK_self : ∀ x : Fin M → ℂ, star (star x ⬝ᵥ K.mulVec x) = star x ⬝ᵥ K.mulVec x := by
    intro x
    rw [hquad_eq x, star_sum]
    simp_rw [star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hKherm i j]; ring
  have hK_psd : K.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hK_herm, fun x => ?_⟩
    have hre := (hKquad x).1
    have hself : star (star x ⬝ᵥ K.mulVec x) = star x ⬝ᵥ K.mulVec x := hK_self x
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · simpa [hquad_eq x] using hre
    · have him : (star x ⬝ᵥ K.mulVec x).im = 0 := by
        have hconj := congrArg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at hconj
        linarith
      simp [him]
  have hK_le_one : (1 - K).PosSemidef := by
    have h1K_herm : (1 - K).IsHermitian := Matrix.isHermitian_one.sub hK_herm
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1K_herm, fun x => ?_⟩
    have hre := (hKquad x).2
    have hdot : star x ⬝ᵥ (1 - K).mulVec x =
        (∑ i, ((‖x i‖ ^ 2 : ℝ) : ℂ)) - (∑ i, ∑ j, star (x i) * K i j * x j) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hquad_eq x]
      congr 1
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [hdot]
      simp only [Complex.zero_re, Complex.sub_re]
      rw [Complex.re_sum]
      simp only [Complex.ofReal_re]
      linarith
    · have hself : star (star x ⬝ᵥ (1 - K).mulVec x) = star x ⬝ᵥ (1 - K).mulVec x := by
        have h1 : (star x ⬝ᵥ (1 - K).mulVec x) =
            (∑ i, ((‖x i‖ ^ 2 : ℝ) : ℂ)) - (star x ⬝ᵥ K.mulVec x) := by
          rw [hdot, hquad_eq x]
        rw [h1, star_sub]
        congr 1
        · rw [star_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
        · exact hK_self x
      have him : (star x ⬝ᵥ (1 - K).mulVec x).im = 0 := by
        have hconj := congrArg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at hconj
        linarith
      simp [him]
  have hρ_bounds : ∀ i : Fin M, 0 ≤ ρ i ∧ ρ i ≤ 1 := by
    intro i
    have h1 := hK_psd.diag_nonneg (i := i)
    have h2 := hK_le_one.diag_nonneg (i := i)
    rw [hKdiag i] at h1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, hKdiag i] at h2
    have h1' : (0 : ℝ) ≤ ρ i := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ 1 - ρ i := by
      have : ((1 - ρ i : ℝ) : ℂ) = 1 - (ρ i : ℂ) := by push_cast; rfl
      rw [← this] at h2
      exact_mod_cast h2
    exact ⟨h1', by linarith⟩
  set R : ℝ := Real.sqrt (Real.sqrt X * Real.log (N : ℝ))
  have hR_ge1 : (1 : ℝ) ≤ R := by
    have : (1 : ℝ) ≤ Real.sqrt X * Real.log (N : ℝ) := by nlinarith
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ R := Real.sqrt_le_sqrt this
  set u : ℝ := 31 * R
  set grid : Fin (N + 1) → ℝ := fun g => 2 * L * (g.val : ℝ) / (N : ℝ)
  set E : Fin (N + 1) → Fin 4 → Finset (Fin M) → Prop := fun g d S =>
    let a : Fin M → ℝ := match d with
      | 0 => fun i => Real.cos (γ i * grid g)
      | 1 => fun i => -Real.cos (γ i * grid g)
      | 2 => fun i => Real.sin (γ i * grid g)
      | 3 => fun i => -Real.sin (γ i * grid g)
    u < ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i
  have hbad_sub : ∀ S : Finset (Fin M),
      (∃ y ∈ Set.Icc (0 : ℝ) (2 * L), 64 * R <
        ‖∑ i : Fin M, (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))‖) →
      ∃ g : Fin (N + 1), ∃ d : Fin 4, E g d S := by
    rintro S ⟨y, ⟨hy0, hy2L⟩, hy_gt⟩
    set k : ℕ := ⌊y * (N : ℝ) / (2 * L)⌋₊
    have hk_le : k ≤ N := by
      apply Nat.floor_le_of_le
      have h1 : y * (N : ℝ) ≤ (2 * L) * (N : ℝ) := by nlinarith
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    set g : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
    have hdist : |y - grid g| ≤ 2 * L / (N : ℝ) := by
      have hnn : 0 ≤ y * (N : ℝ) / (2 * L) := by positivity
      have hk1 : (k : ℝ) ≤ y * (N : ℝ) / (2 * L) := Nat.floor_le hnn
      have hk2 : y * (N : ℝ) / (2 * L) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hgrid_eq : grid g = (k : ℝ) * (2 * L / (N : ℝ)) := by
        simp only [grid, g]; ring
      rw [hgrid_eq]
      have hlo : (k : ℝ) * (2 * L / (N : ℝ)) ≤ y := by
        have := mul_le_mul_of_nonneg_right hk1 (by positivity : (0 : ℝ) ≤ 2 * L / (N : ℝ))
        have hsimp : y * (N : ℝ) / (2 * L) * (2 * L / (N : ℝ)) = y := by
          field_simp [ne_of_gt hL_pos, show (N : ℝ) ≠ 0 by linarith]
        linarith
      have hhi : y ≤ ((k : ℝ) + 1) * (2 * L / (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_right (le_of_lt hk2) (by positivity : (0 : ℝ) ≤ 2 * L / (N : ℝ))
        have hsimp : y * (N : ℝ) / (2 * L) * (2 * L / (N : ℝ)) = y := by
          field_simp [ne_of_gt hL_pos, show (N : ℝ) ≠ 0 by linarith]
        linarith
      rw [abs_le]
      constructor <;> linarith
    set Zy : ℂ := ∑ i : Fin M, (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))
    set Zg : ℂ := ∑ i : Fin M, (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ i * grid g : ℝ) : ℂ))
    have hlip : ‖Zy - Zg‖ ≤ 1 := by
      have hsub : Zy - Zg = ∑ i : Fin M, (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ)) -
           Complex.exp (Complex.I * ((γ i * grid g : ℝ) : ℂ))) := by
        simp only [Zy, Zg, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hsub]
      calc ‖∑ i : Fin M, _‖
          ≤ ∑ i : Fin M, ‖(((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ)) -
               Complex.exp (Complex.I * ((γ i * grid g : ℝ) : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin M, (Real.sqrt X / L) * (2 * L / (N : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hcoeff : |(if i ∈ S then (1 : ℝ) else 0) - ρ i| ≤ 1 := by
              have hρ := hρ_bounds i
              split_ifs <;> rw [abs_le] <;> constructor <;> linarith
            have hexp := norm_exp_I_sub_exp_I_le (γ i * y) (γ i * grid g)
            have hγ := hγ_bound i
            have habs : |γ i * y - γ i * grid g| ≤ (Real.sqrt X / L) * (2 * L / (N : ℝ)) := by
              rw [← mul_sub, abs_mul, abs_of_nonneg hγ.1]
              exact mul_le_mul hγ.2 hdist (abs_nonneg _) (by positivity)
            calc |(if i ∈ S then (1 : ℝ) else 0) - ρ i| * _
                ≤ 1 * |γ i * y - γ i * grid g| :=
                  mul_le_mul hcoeff hexp (norm_nonneg _) (by norm_num)
              _ = |γ i * y - γ i * grid g| := one_mul _
              _ ≤ (Real.sqrt X / L) * (2 * L / (N : ℝ)) := habs
        _ = (M : ℝ) * ((Real.sqrt X / L) * (2 * L / (N : ℝ))) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ Real.sqrt X * ((Real.sqrt X / L) * (2 * L / (N : ℝ))) := by
            exact mul_le_mul_of_nonneg_right hM_le_sqrtX (by positivity)
        _ = 1 := by
            have hN_eq : (N : ℝ) = 2 * X := by simp only [X]; ring
            field_simp [ne_of_gt hL_pos, show (N : ℝ) ≠ 0 by linarith]
            rw [Real.sq_sqrt (le_of_lt hX_pos), hN_eq]; ring
    have hZg_gt : 62 * R < ‖Zg‖ := by
      have htri : ‖Zy‖ ≤ ‖Zg‖ + ‖Zy - Zg‖ := by
        have := norm_add_le Zg (Zy - Zg)
        simpa using this
      linarith
    have hre_im : ‖Zg‖ ≤ |Zg.re| + |Zg.im| := Complex.norm_le_abs_re_add_abs_im Zg
    have hZg_re : Zg.re = ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * Real.cos (γ i * grid g) := by
      simp only [Zg, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    have hZg_im : Zg.im = ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * Real.sin (γ i * grid g) := by
      simp only [Zg, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    refine ⟨g, ?_⟩
    by_cases hre : u < |Zg.re|
    · rcases lt_abs.mp hre with hpos | hneg
      · refine ⟨0, ?_⟩
        simpa [E, hZg_re] using hpos
      · refine ⟨1, ?_⟩
        simpa [E, hZg_re, mul_neg, Finset.sum_neg_distrib] using hneg
    · have him : u < |Zg.im| := by linarith
      rcases lt_abs.mp him with hpos | hneg
      · refine ⟨2, ?_⟩
        simpa [E, hZg_im] using hpos
      · refine ⟨3, ?_⟩
        simpa [E, hZg_im, mul_neg, Finset.sum_neg_distrib] using hneg
  have hsingle : ∀ (g : Fin (N + 1)) (d : Fin 4),
      letI : DecidablePred (E g d) := Classical.decPred _
      (∑ S ∈ Finset.univ.filter (E g d), p S) ≤ Real.exp (-5 * Real.log (N : ℝ)) := by
    intro g d
    letI : DecidablePred (E g d) := Classical.decPred _
    set a : Fin M → ℝ := match d with
      | 0 => fun i => Real.cos (γ i * grid g)
      | 1 => fun i => -Real.cos (γ i * grid g)
      | 2 => fun i => Real.sin (γ i * grid g)
      | 3 => fun i => -Real.sin (γ i * grid g)
    have ha : ∀ i, |a i| ≤ 1 := by
      intro i
      fin_cases d <;> simp [a, Real.abs_cos_le_one, Real.abs_sin_le_one]
    set t : ℝ := min 1 (u / (2 * Real.sqrt X))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htail := dpp_tail_bound K ρ p hK_herm hK_psd hK_le_one hKdiag hp_nonneg hdpp a ha t ht0 ht1 u
    have hfilter_eq : Finset.univ.filter (E g d) =
        Finset.univ.filter (fun S : Finset (Fin M) =>
          u < ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0) - ρ i) * a i) := by
      ext S; simp [E, a]
    rw [hfilter_eq]
    refine le_trans htail (Real.exp_le_exp.mpr ?_)
    have hM_term : -t * u + t ^ 2 * (M : ℝ) ≤ -t * u + t ^ 2 * Real.sqrt X := by
      nlinarith [sq_nonneg t]
    refine le_trans hM_term ?_
    by_cases hcase : u / (2 * Real.sqrt X) ≤ 1
    · have ht_eq : t = u / (2 * Real.sqrt X) := min_eq_right hcase
      rw [ht_eq]
      have hsq : -(u / (2 * Real.sqrt X)) * u + (u / (2 * Real.sqrt X)) ^ 2 * Real.sqrt X =
          -(u ^ 2 / (4 * Real.sqrt X)) := by
        field_simp [ne_of_gt hsqrtX_pos]; ring
      rw [hsq]
      have hRsq : R ^ 2 = Real.sqrt X * Real.log (N : ℝ) := Real.sq_sqrt (by positivity)
      have hu2 : u ^ 2 / (4 * Real.sqrt X) = (961 / 4 : ℝ) * Real.log (N : ℝ) := by
        simp only [u]
        have : (31 * R) ^ 2 = 961 * (Real.sqrt X * Real.log (N : ℝ)) := by
          rw [mul_pow, hRsq]; norm_num
        rw [this]
        field_simp [ne_of_gt hsqrtX_pos]
      rw [hu2]
      linarith
    · push_neg at hcase
      have ht_eq : t = 1 := min_eq_left (le_of_lt hcase)
      rw [ht_eq]
      have hu_gt : 2 * Real.sqrt X < u := (one_lt_div (by positivity)).mp hcase
      have hR_lb : Real.log (N : ℝ) / 2 ≤ R := by
        have h1 : (Real.log (N : ℝ) / 2) ^ 2 ≤ Real.sqrt X * Real.log (N : ℝ) := by
          nlinarith
        calc Real.log (N : ℝ) / 2 = Real.sqrt ((Real.log (N : ℝ) / 2) ^ 2) :=
              (Real.sqrt_sq (by linarith)).symm
          _ ≤ R := Real.sqrt_le_sqrt h1
      nlinarith
  classical
  have hunion :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
        ∃ y ∈ Set.Icc (0 : ℝ) (2 * L), 64 * R <
          ‖∑ i : Fin M, (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))‖), p S) ≤
      ∑ g : Fin (N + 1), ∑ d : Fin 4, ∑ S ∈ Finset.univ.filter (E g d), p S := by
    have hpt : ∀ S : Finset (Fin M),
        (if (∃ y ∈ Set.Icc (0 : ℝ) (2 * L), 64 * R <
          ‖∑ i : Fin M, (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))‖) then p S else 0) ≤
        ∑ g : Fin (N + 1), ∑ d : Fin 4, if E g d S then p S else 0 := by
      intro S
      split_ifs with hS
      · rcases hbad_sub S hS with ⟨g₀, d₀, hgd⟩
        have h1 : (if E g₀ d₀ S then p S else 0) ≤ ∑ d : Fin 4, if E g₀ d S then p S else 0 :=
          Finset.single_le_sum (f := fun d : Fin 4 => if E g₀ d S then p S else 0)
            (fun d _ => by split_ifs <;> [exact hp_nonneg S; exact le_rfl]) (Finset.mem_univ d₀)
        have h2 : (∑ d : Fin 4, if E g₀ d S then p S else 0) ≤
            ∑ g : Fin (N + 1), ∑ d : Fin 4, if E g d S then p S else 0 :=
          Finset.single_le_sum (f := fun g : Fin (N + 1) => ∑ d : Fin 4, if E g d S then p S else 0)
            (fun g _ => Finset.sum_nonneg fun d _ => by split_ifs <;> [exact hp_nonneg S; exact le_rfl]) (Finset.mem_univ g₀)
        rw [if_pos hgd] at h1
        exact le_trans h1 h2
      · exact Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun d _ => by
          split_ifs <;> [exact hp_nonneg S; exact le_rfl]
    rw [Finset.sum_filter]
    calc (∑ S : Finset (Fin M), if (∃ y ∈ Set.Icc (0 : ℝ) (2 * L), 64 * R <
          ‖∑ i : Fin M, (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))‖) then p S else 0)
        ≤ ∑ S : Finset (Fin M), ∑ g : Fin (N + 1), ∑ d : Fin 4, if E g d S then p S else 0 :=
          Finset.sum_le_sum fun S _ => hpt S
      _ = ∑ g : Fin (N + 1), ∑ d : Fin 4, ∑ S ∈ Finset.univ.filter (E g d), p S := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter]
  have hsum_bound :
      (∑ g : Fin (N + 1), ∑ d : Fin 4, ∑ S ∈ Finset.univ.filter (E g d), p S) ≤
      (4 * ((N : ℝ) + 1)) * Real.exp (-5 * Real.log (N : ℝ)) := by
    calc (∑ g : Fin (N + 1), ∑ d : Fin 4, ∑ S ∈ Finset.univ.filter (E g d), p S)
        ≤ ∑ _g : Fin (N + 1), ∑ _d : Fin 4, Real.exp (-5 * Real.log (N : ℝ)) :=
          Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun d _ => hsingle g d
      _ = (4 * ((N : ℝ) + 1)) * Real.exp (-5 * Real.log (N : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          ring
  have hexp_N : Real.exp (-5 * Real.log (N : ℝ)) = 1 / (N : ℝ) ^ 5 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have h1 : Real.exp (-5 * Real.log (N : ℝ)) = (Real.exp (Real.log (N : ℝ)) ^ 5)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; ring
    rw [h1, Real.exp_log hN_pos, one_div]
  have hfinal : (4 * ((N : ℝ) + 1)) * Real.exp (-5 * Real.log (N : ℝ)) ≤ 1 / (N : ℝ) ^ 2 := by
    rw [hexp_N]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hN2 : (16 : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN3 : 4 * ((N : ℝ) + 1) ≤ (N : ℝ) ^ 3 := by nlinarith
    have hpow : (N : ℝ) ^ 5 = (N : ℝ) ^ 3 * (N : ℝ) ^ 2 := by ring
    rw [hpow]
    nlinarith [sq_nonneg (N : ℝ)]
  have hfilter_congr :
      (∑ S ∈ Finset.univ.filter bad, p S) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
        ∃ y ∈ Set.Icc (0 : ℝ) (2 * L), 64 * R <
          ‖∑ i : Fin M, (((if i ∈ S then (1 : ℝ) else 0) - ρ i : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((γ i * y : ℝ) : ℂ))‖), p S) := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, e, R]
  rw [hfilter_congr]
  exact le_trans (le_trans hunion hsum_bound) hfinal
