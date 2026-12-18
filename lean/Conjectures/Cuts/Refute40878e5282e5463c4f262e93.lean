import Mathlib

private lemma polyVec_natDegree_lt {K : Type} [Field K] {d : ℕ} (hd : 1 ≤ d) (c : Fin d → K) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree < d := by
  have hle : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    calc (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree
        ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (i : ℕ) := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ d - 1 := by have := i.isLt; omega
  omega

private lemma monicOf_natDegree {K : Type} [Field K] (d : ℕ) (c : Fin d → K) :
    (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree = d := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hlt : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree <
        (Polynomial.X ^ d : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      exact polyVec_natDegree_lt (by omega) c
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem Conjectures.Cuts.Refute40878e5282e5463c4f262e93 : ¬ (by
  classical
  exact (
  let monicOf : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let polyVec : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (monicOf K d) Finset.univ;
  let vecFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polyVec K d) Finset.univ;
  let primeFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.filter (Polynomial K) (fun P => Irreducible P) (Classical.decPred _) (monicFinset K d);
  let isHayesChar : ∀ (K : Type) [Field K], Polynomial K → ℕ → (Polynomial K → ℂ) → Prop :=
    fun K _ D l chi => chi 1 = 1 ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → chi (A * B) = chi A * chi B) ∧
      (∀ A : Polynomial K, A.Monic → ¬IsCoprime A D → chi A = 0) ∧
      (∀ A : Polynomial K, A.Monic → IsCoprime A D → ‖chi A‖ = 1) ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → D ∣ (A - B) →
        (∀ i : ℕ, i ≤ l → A.reverse.coeff i = B.reverse.coeff i) → chi A = chi B);
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (c_bnd : ℝ),
    3 ≤ ringChar K → 0 < c_bnd →
    let q : ℕ := Fintype.card K;
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ n₀ : ℕ, ∀ (n U₁ U₂ j₀ sDeg : ℕ) (H S₀ : Polynomial K),
      n₀ ≤ n → c_bnd * (n : ℝ) ≤ (U₁ : ℝ) → (U₁ : ℝ) ≤ (U₂ : ℝ) + 1 →
      U₁ + U₂ = n → H ≠ 0 → H.natDegree ≤ n → S₀.Monic → Squarefree S₀ → IsCoprime S₀ H → S₀.natDegree = sDeg →
      ((sDeg + j₀ : ℕ) : ℝ) ≤ c₀ * (n : ℝ) →
      ∀ (ellP : Polynomial K → (K × K)) (prefixRho : Fin j₀ → K),
      (∀ P : Polynomial K, P.Monic → Irreducible P → P ∣ S₀ → ¬(P ∣ Polynomial.C (ellP P).1) ∨ ¬(P ∣ Polynomial.C (ellP P).2)) →
      let roots : Finset (Polynomial K × Polynomial K × Polynomial K) :=
        @Finset.filter (Polynomial K × Polynomial K × Polynomial K)
          (fun tuv => IsCoprime tuv.1 tuv.2.1 ∧ IsCoprime tuv.1 tuv.2.2 ∧
            H ∣ (tuv.1 * tuv.2.2 - tuv.2.1) ∧
            (∀ P : Polynomial K, P.Monic → Irreducible P → P ∣ S₀ → P ∣ (tuv.1 * Polynomial.C (ellP P).2 - tuv.2.2 * Polynomial.C (ellP P).1)) ∧
            (let rPref : Polynomial K := ∑ j : Fin j₀, Polynomial.C (prefixRho j) * Polynomial.X ^ (j.1 + 1);
             let uRev : Polynomial K := ∑ i : Fin (U₁ + 1), Polynomial.C (tuv.1.coeff (U₁ - i.1)) * Polynomial.X ^ i.1;
             let cRev : Polynomial K := ∑ i : Fin U₁, Polynomial.C (tuv.2.2.coeff (U₁ - 1 - i.1)) * Polynomial.X ^ (i.1 + 1);
             ∀ k : Fin j₀, (rPref * uRev - cRev).coeff (k.1 + 1) = 0))
          (Classical.decPred _) (monicFinset K U₁ ×ˢ (monicFinset K U₂ ×ˢ vecFinset K U₁));
      let prodS : ℝ := ∏ P ∈ (@Finset.filter (Polynomial K) (fun P => P.Monic ∧ Irreducible P ∧ P ∣ S₀) (Classical.decPred _) (UniqueFactorizationMonoid.normalizedFactors S₀).toFinset),
        ((1 : ℝ) / ((q : ℝ) ^ P.natDegree + 1));
      |(roots.card : ℝ) - (1 - (q : ℝ)⁻¹) * (q : ℝ) ^ ((U₁ + U₂ : ℤ) - (j₀ : ℤ)) * prodS|
        ≤ C₀ * (q : ℝ) ^ ((U₁ + U₂ : ℝ) - c₀ * (n : ℝ)))
)) := by
  classical
  intro h
  dsimp only at h
  have hrc : 3 ≤ ringChar (ZMod 3) := by
    rw [ZMod.ringChar_zmod_n]
  obtain ⟨c₀, C₀, hc₀, hC₀, n₀, hmain⟩ := h (ZMod 3) ((1 : ℝ) / 4) hrc (by norm_num)
  have hbase : (1 : ℝ) < (3 : ℝ) ^ (2 * c₀) := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨k₁, hk₁⟩ := pow_unbounded_of_one_lt ((3 : ℝ) / 2 * C₀) hbase
  let k : ℕ := max (max n₀ 1) k₁
  have hk_pos : 1 ≤ k := le_trans (le_max_right n₀ 1) (le_max_left _ _)
  have hkn₀ : n₀ ≤ 2 * k := by
    have : n₀ ≤ k := le_trans (le_max_left n₀ 1) (le_max_left _ _)
    omega
  have hk_ge : k₁ ≤ k := le_max_right _ _
  have hpow_gt : (3 : ℝ) / 2 * C₀ < ((3 : ℝ) ^ (2 * c₀)) ^ k :=
    lt_of_lt_of_le hk₁ (pow_le_pow_right₀ hbase.le hk_ge)
  let H : Polynomial (ZMod 3) := Polynomial.X ^ (2 * k)
  have hHne : H ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hHdeg : H.natDegree = 2 * k := Polynomial.natDegree_X_pow (2 * k)
  have hspec := hmain (2 * k) k k 0 0 H 1 hkn₀
    (by push_cast; linarith) (by linarith) (by omega) hHne (by rw [hHdeg])
    Polynomial.monic_one squarefree_one isCoprime_one_left Polynomial.natDegree_one
    (by simp; positivity) (fun _ => (1, 0)) Fin.elim0
    (fun P _ hP h1 => absurd (isUnit_of_dvd_one h1) hP.not_isUnit)
  have hroots :
      (@Finset.filter (Polynomial (ZMod 3) × Polynomial (ZMod 3) × Polynomial (ZMod 3))
        (fun tuv => IsCoprime tuv.1 tuv.2.1 ∧ IsCoprime tuv.1 tuv.2.2 ∧
          H ∣ (tuv.1 * tuv.2.2 - tuv.2.1) ∧
          (∀ P : Polynomial (ZMod 3), P.Monic → Irreducible P → P ∣ 1 →
            P ∣ (tuv.1 * Polynomial.C (0 : ZMod 3) - tuv.2.2 * Polynomial.C (1 : ZMod 3))) ∧
          (let rPref : Polynomial (ZMod 3) := ∑ j : Fin 0, Polynomial.C (Fin.elim0 j) * Polynomial.X ^ (j.1 + 1);
           let uRev : Polynomial (ZMod 3) := ∑ i : Fin (k + 1), Polynomial.C (tuv.1.coeff (k - i.1)) * Polynomial.X ^ i.1;
           let cRev : Polynomial (ZMod 3) := ∑ i : Fin k, Polynomial.C (tuv.2.2.coeff (k - 1 - i.1)) * Polynomial.X ^ (i.1 + 1);
           ∀ j : Fin 0, (rPref * uRev - cRev).coeff (j.1 + 1) = 0))
        (Classical.decPred _)
        ((@Finset.image (Fin k → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _)
            (fun c => Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) Finset.univ) ×ˢ
          ((@Finset.image (Fin k → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _)
              (fun c => Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) Finset.univ) ×ˢ
            (@Finset.image (Fin k → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _)
              (fun c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) Finset.univ)))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨u, v, c⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with ⟨⟨⟨cu, rfl⟩, ⟨cv, rfl⟩, ⟨cc, rfl⟩⟩, hcop_uv, _, hHdvd, _, _⟩
    set uP := Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (cu i) * Polynomial.X ^ (i : ℕ)
    set vP := Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (cv i) * Polynomial.X ^ (i : ℕ)
    set cP := ∑ i : Fin k, Polynomial.C (cc i) * Polynomial.X ^ (i : ℕ)
    have huDeg : uP.natDegree = k := monicOf_natDegree k cu
    have hvDeg : vP.natDegree = k := monicOf_natDegree k cv
    have hcDeg : cP.natDegree < k := polyVec_natDegree_lt hk_pos cc
    have hdiffDeg : (uP * cP - vP).natDegree < 2 * k := by
      calc (uP * cP - vP).natDegree
          ≤ max (uP * cP).natDegree vP.natDegree := Polynomial.natDegree_sub_le _ _
        _ < 2 * k := by
            rw [max_lt_iff]
            refine ⟨?_, by omega⟩
            calc (uP * cP).natDegree ≤ uP.natDegree + cP.natDegree := Polynomial.natDegree_mul_le
              _ < 2 * k := by omega
    have hzero : uP * cP - vP = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hHdvd hne
      rw [hHdeg] at hle
      omega
    have hv_eq : vP = uP * cP := (sub_eq_zero.mp hzero).symm
    have hu_unit : IsUnit uP := by
      obtain ⟨a, b, hab⟩ := hcop_uv
      rw [hv_eq] at hab
      exact isUnit_iff_exists_inv.mpr ⟨a + b * cP, by linear_combination hab⟩
    have huDeg0 : uP.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
    omega
  rw [hroots] at hspec
  simp only [Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    UniqueFactorizationMonoid.normalizedFactors_one, Multiset.toFinset_zero,
    Finset.filter_empty, Finset.prod_empty, mul_one, ZMod.card, Nat.cast_ofNat,
    sub_zero] at hspec
  have hqpos : (0 : ℝ) < (3 : ℝ) ^ (2 * k) := by positivity
  have hlhs : |(1 - (3 : ℝ)⁻¹) * (3 : ℝ) ^ ((k + k : ℤ))| = (2 / 3 : ℝ) * (3 : ℝ) ^ (2 * k) := by
    have hexp : (3 : ℝ) ^ ((k + k : ℤ)) = (3 : ℝ) ^ (2 * k) := by
      rw [show (k + k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [hexp, abs_of_pos (by positivity)]
    ring
  rw [hlhs] at hspec
  have hrhs : (3 : ℝ) ^ (((k : ℝ) + (k : ℝ)) - c₀ * ((2 * k : ℕ) : ℝ)) =
      (3 : ℝ) ^ (2 * k) * (((3 : ℝ) ^ (2 * c₀)) ^ k)⁻¹ := by
    rw [← Real.rpow_natCast (3 : ℝ) (2 * k), ← Real.rpow_natCast ((3 : ℝ) ^ (2 * c₀)) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    push_cast
    ring
  rw [hrhs] at hspec
  have hpow_pos : (0 : ℝ) < ((3 : ℝ) ^ (2 * c₀)) ^ k := by positivity
  have hdiv : (2 / 3 : ℝ) ≤ C₀ * (((3 : ℝ) ^ (2 * c₀)) ^ k)⁻¹ := by
    have h1 : (2 / 3 : ℝ) * (3 : ℝ) ^ (2 * k) ≤ (C₀ * (((3 : ℝ) ^ (2 * c₀)) ^ k)⁻¹) * (3 : ℝ) ^ (2 * k) := by
      linarith
    exact le_of_mul_le_mul_right h1 hqpos
  have hmul : (2 / 3 : ℝ) * ((3 : ℝ) ^ (2 * c₀)) ^ k ≤ C₀ := by
    have := mul_le_mul_of_nonneg_right hdiv hpow_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at this
  linarith
