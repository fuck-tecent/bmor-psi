import Conjectures.Goldbach.F2tPart23EvenSlicesExpDecay.Part23b2Theorem13EvenBranch

/-!
Unconditional exponential-saving Chowla bound on even-branch Frobenius-split slices
F_{m, floor(theta * m)}(F_2) for arbitrary even order 2s >= 2 and 1/2 < theta < 1.

Adapted from https://github.com/CappuChira/fq-char2-full-chowla-collapse (MIT License),
Part23b2Theorem13EvenBranch and its transitive dependencies.
-/

open Polynomial Finset BigOperators
open scoped Classical

private noncomputable def degLTEquivFunZ2 (n : ℕ) :
    (Fin n → ZMod 2) ≃ Polynomial.degreeLT (ZMod 2) n where
  toFun f := ⟨∑ j : Fin n, Polynomial.C (f j) * Polynomial.X ^ (j : ℕ), by
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr (fun j _ => ?_)
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j.1 (f j)) (WithBot.coe_lt_coe.mpr j.2)⟩
  invFun p j := p.1.coeff j.1
  left_inv f := funext fun i => by
    dsimp only
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : ¬ i.1 = j.1 := fun h => hji (Fin.ext h.symm)
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  right_inv p := Subtype.ext (by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have hne : ¬ k = j.1 := fun h => hjk (Fin.ext h.symm)
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega), mul_zero])]
      have hmem := Polynomial.mem_degreeLT.mp p.2
      exact ((Polynomial.degree_lt_iff_coeff_zero p.1 n).mp hmem k (by omega)).symm)

private noncomputable def monicEquivFunZ2 (n : ℕ) :
    (Fin n → ZMod 2) ≃ Char2Chowla.Part7.MonicDeg n where
  toFun f := ⟨Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (f j) * Polynomial.X ^ (j : ℕ), by
    have hr := (degLTEquivFunZ2 n f).2
    have hlt : (∑ j : Fin n, Polynomial.C (f j) * Polynomial.X ^ (j : ℕ)).degree <
        (Polynomial.X ^ n : (ZMod 2)[X]).degree := by
      rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp hr
    refine ⟨(Polynomial.monic_X_pow n).add_of_left hlt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩
  invFun F j := F.1.coeff j.1
  left_inv f := funext fun i => by
    dsimp only
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (Nat.ne_of_lt i.2), zero_add]
    exact congrFun ((degLTEquivFunZ2 n).left_inv f) i
  right_inv F := Subtype.ext (by
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < n
    · rw [ite_eq_right (Nat.ne_of_lt hk), zero_add, Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have hne : ¬ k = j.1 := fun h => hjk (Fin.ext h.symm)
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega), mul_zero]), add_zero]
      by_cases hkn : k = n
      · subst hkn
        rw [ite_eq_left rfl]
        have hlc := F.2.1.coeff_natDegree
        rw [F.2.2] at hlc
        exact hlc.symm
      · rw [ite_eq_right hkn]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)).symm)

private theorem muZ2_eq_part7 (F : Polynomial (ZMod 2)) :
    @ite ℤ (Squarefree F) (Classical.propDecidable _)
      ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0 =
    Char2Chowla.Part7.muZMod2 F := by
  by_cases hsf : Squarefree F
  · rw [ite_eq_left hsf, Char2Chowla.Part7.mu_eq_pow_factors F hsf]
    congr 1
    exact Multiset.card_map _ _
  · rw [ite_eq_right hsf, Char2Chowla.Part7.mu_of_not_squarefree F hsf]

theorem Conjectures.Goldbach.F2tPart23EvenSlicesExpDecay : (∀ (s : ℕ), 1 ≤ s → ∀ (h : Fin (2 * s) → Polynomial (ZMod 2)), Function.Injective h → ∀ (θ : ℝ), (1 : ℝ) / 2 < θ → θ < 1 → ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 2 ≤ m → let muZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0; let monicZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let d₁ : ℕ := Nat.floor (θ * (m : ℝ)); (1 / ((2 : ℝ) ^ m * (2 : ℝ) ^ (d₁ + 1))) * |((∑ f₀ : Fin m → ZMod 2, ∑ f₁ : Fin (d₁ + 1) → ZMod 2, ∏ j : Fin (2 * s), muZ2 ((monicZ2 m f₀) ^ 2 + Polynomial.X * (degLTZ2 (d₁ + 1) f₁) ^ 2 + (h j) ^ 2) : ℤ) : ℝ)| ≤ C * Real.exp (-c * (m : ℝ))) := by
  intro s hs h hinj θ hθ1 hθ2
  obtain ⟨C₀, hC₀pos, hmain⟩ :=
    Char2Chowla.Part23b2.theorem_1_3_i_exponential_saving s hs h hinj θ hθ1 hθ2
  set δ : ℝ := Char2Chowla.Part23b1.deltaTheta θ
  have hδpos : 0 < δ := Char2Chowla.Part23b1.deltaTheta_pos hθ1 hθ2
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := δ * Real.log 2 / 2
  have hcpos : 0 < c := by positivity
  set N : ℕ := Nat.ceil (Char2Chowla.Part23b1.Cexp s)
  have hNfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  set K : ℝ := (N.factorial : ℝ) / c ^ N
  have hKpos : 0 < K := by positivity
  refine ⟨C₀ * K, c, mul_pos hC₀pos hKpos, hcpos, fun m hm => ?_⟩
  dsimp only
  set d₁ : ℕ := Nat.floor (θ * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_lt : d₁ < m := by
    have h1 : (d₁ : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
    have h2 : θ * (m : ℝ) < (m : ℝ) := by nlinarith
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hcard : (Fintype.card (Char2Chowla.Part7.FamilyFmd m d₁) : ℝ) =
      (2 : ℝ) ^ m * (2 : ℝ) ^ (d₁ + 1) := by
    rw [Char2Chowla.Part7.family_Fmd_card_exact m d₁ hd_lt, add_assoc, pow_add]
    push_cast; rfl
  have hsum_eq :
      ((∑ f₀ : Fin m → ZMod 2, ∑ f₁ : Fin (d₁ + 1) → ZMod 2,
          ∏ j : Fin (2 * s),
            @ite ℤ (Squarefree ((Polynomial.X ^ m + ∑ j' : Fin m, Polynomial.C (f₀ j') * Polynomial.X ^ (j' : ℕ)) ^ 2 +
              Polynomial.X * (∑ j' : Fin (d₁ + 1), Polynomial.C (f₁ j') * Polynomial.X ^ (j' : ℕ)) ^ 2 + (h j) ^ 2))
              (Classical.propDecidable _)
              ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _
                ((Polynomial.X ^ m + ∑ j' : Fin m, Polynomial.C (f₀ j') * Polynomial.X ^ (j' : ℕ)) ^ 2 +
                  Polynomial.X * (∑ j' : Fin (d₁ + 1), Polynomial.C (f₁ j') * Polynomial.X ^ (j' : ℕ)) ^ 2 + (h j) ^ 2)).card) 0 : ℤ) : ℝ) =
      ∑ F ∈ (Finset.univ : Finset (Char2Chowla.Part7.FamilyFmd m d₁)),
        ((∏ j : Fin (2 * s), Char2Chowla.Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ) := by
    have hZ :
        (∑ f₀ : Fin m → ZMod 2, ∑ f₁ : Fin (d₁ + 1) → ZMod 2,
          ∏ j : Fin (2 * s),
            @ite ℤ (Squarefree ((Polynomial.X ^ m + ∑ j' : Fin m, Polynomial.C (f₀ j') * Polynomial.X ^ (j' : ℕ)) ^ 2 +
              Polynomial.X * (∑ j' : Fin (d₁ + 1), Polynomial.C (f₁ j') * Polynomial.X ^ (j' : ℕ)) ^ 2 + (h j) ^ 2))
              (Classical.propDecidable _)
              ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _
                ((Polynomial.X ^ m + ∑ j' : Fin m, Polynomial.C (f₀ j') * Polynomial.X ^ (j' : ℕ)) ^ 2 +
                  Polynomial.X * (∑ j' : Fin (d₁ + 1), Polynomial.C (f₁ j') * Polynomial.X ^ (j' : ℕ)) ^ 2 + (h j) ^ 2)).card) 0) =
        ∑ F : Char2Chowla.Part7.FamilyFmd m d₁,
          ∏ j : Fin (2 * s), Char2Chowla.Part7.muZMod2 (F.1 + (h j) ^ 2) := by
      let fProd : (Fin m → ZMod 2) × (Fin (d₁ + 1) → ZMod 2) → ℤ := fun p =>
        ∏ j : Fin (2 * s),
          @ite ℤ (Squarefree ((Polynomial.X ^ m + ∑ j' : Fin m, Polynomial.C (p.1 j') * Polynomial.X ^ (j' : ℕ)) ^ 2 +
            Polynomial.X * (∑ j' : Fin (d₁ + 1), Polynomial.C (p.2 j') * Polynomial.X ^ (j' : ℕ)) ^ 2 + (h j) ^ 2))
            (Classical.propDecidable _)
            ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _
              ((Polynomial.X ^ m + ∑ j' : Fin m, Polynomial.C (p.1 j') * Polynomial.X ^ (j' : ℕ)) ^ 2 +
                Polynomial.X * (∑ j' : Fin (d₁ + 1), Polynomial.C (p.2 j') * Polynomial.X ^ (j' : ℕ)) ^ 2 + (h j) ^ 2)).card) 0
      change (∑ f₀ : Fin m → ZMod 2, ∑ f₁ : Fin (d₁ + 1) → ZMod 2, fProd (f₀, f₁)) = _
      rw [← Fintype.sum_prod_type fProd]
      let e := (Equiv.prodCongr (monicEquivFunZ2 m) (degLTEquivFunZ2 (d₁ + 1))).trans
        (Char2Chowla.Part7.fmdEquiv m d₁)
      exact Fintype.sum_equiv e fProd _ (fun p => Finset.prod_congr rfl (fun j _ => muZ2_eq_part7 _))
    rw [hZ]; push_cast; rfl
  have h1 := hmain m (by omega) Finset.univ (Char2Chowla.Part23b1.isEvenCosetInvariant_univ m d₁)
  rw [hcard] at h1
  rw [hsum_eq]
  refine h1.trans ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hpow_le : (m : ℝ) ^ Char2Chowla.Part23b1.Cexp s ≤ (m : ℝ) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil _)
  have hexp_fac : (c * (m : ℝ)) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) N
  have hmN_le : (m : ℝ) ^ N ≤ K * Real.exp (c * (m : ℝ)) := by
    have hcm : (c * (m : ℝ)) ^ N = c ^ N * (m : ℝ) ^ N := mul_pow c (m : ℝ) N
    have hdiv : (m : ℝ) ^ N = K * ((c * (m : ℝ)) ^ N / (N.factorial : ℝ)) := by
      rw [hcm]; dsimp only [K]; field_simp [hNfac.ne', (pow_pos hcpos N).ne']
    rw [hdiv]
    exact mul_le_mul_of_nonneg_left hexp_fac hKpos.le
  have h2pow : (2 : ℝ) ^ (-δ * (m : ℝ)) = Real.exp (-(c * (m : ℝ))) * Real.exp (-c * (m : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1
    dsimp only [c]
    ring
  have hpoly_exp : (m : ℝ) ^ Char2Chowla.Part23b1.Cexp s * (2 : ℝ) ^ (-δ * (m : ℝ)) ≤
      K * Real.exp (-c * (m : ℝ)) := by
    rw [h2pow]
    calc (m : ℝ) ^ Char2Chowla.Part23b1.Cexp s * (Real.exp (-(c * (m : ℝ))) * Real.exp (-c * (m : ℝ)))
        ≤ (K * Real.exp (c * (m : ℝ))) * (Real.exp (-(c * (m : ℝ))) * Real.exp (-c * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (hpow_le.trans hmN_le) (by positivity)
      _ = K * (Real.exp (c * (m : ℝ)) * Real.exp (-(c * (m : ℝ)))) * Real.exp (-c * (m : ℝ)) := by ring
      _ = K * Real.exp (-c * (m : ℝ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc C₀ * (m : ℝ) ^ Char2Chowla.Part23b1.Cexp s * (2 : ℝ) ^ (-δ * (m : ℝ))
      = C₀ * ((m : ℝ) ^ Char2Chowla.Part23b1.Cexp s * (2 : ℝ) ^ (-δ * (m : ℝ))) := by ring
    _ ≤ C₀ * (K * Real.exp (-c * (m : ℝ))) := mul_le_mul_of_nonneg_left hpoly_exp hC₀pos.le
    _ = C₀ * K * Real.exp (-c * (m : ℝ)) := by ring
