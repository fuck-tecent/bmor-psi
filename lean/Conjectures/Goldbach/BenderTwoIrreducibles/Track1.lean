import Conjectures.Goldbach.BenderTwoIrreducibles.Core

open scoped BigOperators

namespace BenderTrack1

open BenderCore

/-! ### Section 1: Total degree, division by monic `F`, and resultant degree/nonvanishing -/

private lemma p1_totalDeg_le_iff {R : Type*} [Semiring R]
    (F : Polynomial (Polynomial R)) (m : ℕ) :
    totalDeg F ≤ m ↔ ∀ j, F.coeff j ≠ 0 → j + (F.coeff j).natDegree ≤ m := by
  simp [totalDeg, Finset.sup_le_iff, Polynomial.mem_support_iff]

private lemma p1_totalDeg_zero {R : Type*} [Semiring R] :
    totalDeg (0 : Polynomial (Polynomial R)) = 0 := by
  simp [totalDeg]

private lemma p1_natDegree_le_totalDeg {R : Type*} [Semiring R]
    (F : Polynomial (Polynomial R)) : F.natDegree ≤ totalDeg F := by
  by_cases hF : F = 0
  · simp [hF, p1_totalDeg_zero]
  · have hmem : F.natDegree ∈ F.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF)
    exact le_trans (Nat.le_add_right _ _)
      (Finset.le_sup (f := fun j => j + (F.coeff j).natDegree) hmem)

private lemma p1_totalDeg_C_C {R : Type*} [Semiring R] (c : R) :
    totalDeg (Polynomial.C (Polynomial.C c)) = 0 := by
  refine Nat.le_zero.mp ?_
  rw [p1_totalDeg_le_iff]
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; simp
  · rw [Polynomial.coeff_C_of_ne_zero hj0] at hj; exact absurd rfl hj

private lemma p1_natDegree_sum_le {R ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (m : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ m) :
    (∑ i ∈ s, f i).natDegree ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma p1_totalDeg_monomial {R : Type*} [Semiring R]
    (j : ℕ) (p : Polynomial R) (hp : p ≠ 0) :
    totalDeg (Polynomial.monomial j p) = j + p.natDegree := by
  simp [totalDeg, Polynomial.support_monomial j hp]

private lemma p1_totalDeg_monomial_le {R : Type*} [Semiring R]
    (j : ℕ) (p : Polynomial R) :
    totalDeg (Polynomial.monomial j p) ≤ j + p.natDegree := by
  by_cases hp : p = 0
  · simp [hp, p1_totalDeg_zero]
  · rw [p1_totalDeg_monomial j p hp]

private lemma p1_totalDeg_add_le {R : Type*} [Semiring R]
    (A B : Polynomial (Polynomial R)) :
    totalDeg (A + B) ≤ max (totalDeg A) (totalDeg B) := by
  rw [p1_totalDeg_le_iff]
  intro j hj
  rw [Polynomial.coeff_add] at hj ⊢
  by_cases hA : A.coeff j = 0
  · rw [hA, zero_add] at hj ⊢
    exact le_trans ((p1_totalDeg_le_iff B _).mp le_rfl j hj) (le_max_right _ _)
  · by_cases hB : B.coeff j = 0
    · rw [hB, add_zero] at hj ⊢
      exact le_trans ((p1_totalDeg_le_iff A _).mp le_rfl j hj) (le_max_left _ _)
    · have h1 := (p1_totalDeg_le_iff A _).mp le_rfl j hA
      have h2 := (p1_totalDeg_le_iff B _).mp le_rfl j hB
      have hdeg := Polynomial.natDegree_add_le (A.coeff j) (B.coeff j)
      omega

private lemma p1_totalDeg_neg {R : Type*} [Ring R]
    (A : Polynomial (Polynomial R)) : totalDeg (-A) = totalDeg A := by
  simp [totalDeg]

private lemma p1_totalDeg_sub_le {R : Type*} [Ring R]
    (A B : Polynomial (Polynomial R)) :
    totalDeg (A - B) ≤ max (totalDeg A) (totalDeg B) := by
  rw [sub_eq_add_neg, ← p1_totalDeg_neg B]
  exact p1_totalDeg_add_le A (-B)

private lemma p1_totalDeg_smul_le {R : Type*} [CommRing R]
    (c : R) (A : Polynomial (Polynomial R)) :
    totalDeg (Polynomial.C (Polynomial.C c) * A) ≤ totalDeg A := by
  rw [p1_totalDeg_le_iff]
  intro j hj
  rw [Polynomial.coeff_C_mul] at hj ⊢
  have hAj : A.coeff j ≠ 0 := right_ne_zero_of_mul hj
  have h1 := (p1_totalDeg_le_iff A _).mp le_rfl j hAj
  have h2 : (Polynomial.C c * A.coeff j).natDegree ≤ (A.coeff j).natDegree :=
    Polynomial.natDegree_C_mul_le c (A.coeff j)
  omega

private lemma p1_totalDeg_mul_le {R : Type*} [CommRing R]
    (A B : Polynomial (Polynomial R)) :
    totalDeg (A * B) ≤ totalDeg A + totalDeg B := by
  rw [p1_totalDeg_le_iff]
  intro n hn
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn ⊢
  dsimp only at hn ⊢
  have hterm : ∀ i ∈ Finset.range n.succ,
      A.coeff i * B.coeff (n - i) ≠ 0 →
        n + (A.coeff i * B.coeff (n - i)).natDegree ≤ totalDeg A + totalDeg B := by
    intro i hi hmul
    have hAx : A.coeff i ≠ 0 := left_ne_zero_of_mul hmul
    have hBx : B.coeff (n - i) ≠ 0 := right_ne_zero_of_mul hmul
    have h1 := (p1_totalDeg_le_iff A _).mp le_rfl i hAx
    have h2 := (p1_totalDeg_le_iff B _).mp le_rfl (n - i) hBx
    have h3 := Polynomial.natDegree_mul_le (p := A.coeff i) (q := B.coeff (n - i))
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega
  obtain ⟨i₀, hi₀, hi₀ne⟩ : ∃ i ∈ Finset.range n.succ, A.coeff i * B.coeff (n - i) ≠ 0 := by
    by_contra! hall
    exact hn (Finset.sum_eq_zero hall)
  have hbase : n ≤ totalDeg A + totalDeg B := by
    have := hterm i₀ hi₀ hi₀ne; omega
  have hsum_deg : (∑ i ∈ Finset.range n.succ, A.coeff i * B.coeff (n - i)).natDegree ≤
      totalDeg A + totalDeg B - n := by
    refine p1_natDegree_sum_le _ _ _ fun i hi => ?_
    by_cases h0 : A.coeff i * B.coeff (n - i) = 0
    · simp [h0]
    · have := hterm i hi h0; omega
  omega

private lemma p1_totalDeg_pow_le {R : Type*} [CommRing R]
    (A : Polynomial (Polynomial R)) (m : ℕ) :
    totalDeg (A ^ m) ≤ m * totalDeg A := by
  induction m with
  | zero =>
    have h1 : (1 : Polynomial (Polynomial R)) = Polynomial.C (Polynomial.C 1) := by simp
    rw [pow_zero, zero_mul, h1, p1_totalDeg_C_C]
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (p1_totalDeg_mul_le (A ^ m) A) (Nat.add_le_add_right ih _)

private lemma p1_totalDeg_sum_le {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Polynomial (Polynomial R)) (m : ℕ)
    (hf : ∀ i ∈ s, totalDeg (f i) ≤ m) :
    totalDeg (∑ i ∈ s, f i) ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => simp [p1_totalDeg_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    refine le_trans (p1_totalDeg_add_le _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma p1_modByMonic_totalDeg_le {R : Type*} [CommRing R] [IsDomain R]
    {F : Polynomial (Polynomial R)} {d : ℕ}
    (hMonic : F.Monic) (hDegY : F.natDegree = d) (hd : 1 ≤ d) (hTotF : totalDeg F ≤ d)
    (P : Polynomial (Polynomial R)) (h : ℕ) (hTotP : totalDeg P ≤ h) :
    totalDeg (Polynomial.modByMonic P F) ≤ h := by
  suffices ∀ N, ∀ P : Polynomial (Polynomial R), P.natDegree ≤ N → totalDeg P ≤ h →
      totalDeg (Polynomial.modByMonic P F) ≤ h from
    this P.natDegree P le_rfl hTotP
  intro N
  induction N with
  | zero =>
    intro P hPN hPh
    have hlt : P.degree < F.degree := by
      by_cases hP0 : P = 0
      · rw [hP0, Polynomial.degree_zero,
          Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hMonic), hDegY]
        exact WithBot.bot_lt_coe d
      · rw [Polynomial.degree_eq_natDegree hP0,
          Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hMonic), hDegY]
        exact Nat.cast_lt.mpr (by omega)
    rwa [Polynomial.modByMonic_eq_self_iff hMonic |>.mpr hlt]
  | succ N ih =>
    intro P hPN hPh
    by_cases hP0 : P = 0
    · subst hP0; simp [p1_totalDeg_zero]
    by_cases hltN : P.natDegree ≤ N
    · exact ih P hltN hPh
    have hdegP : P.natDegree = N + 1 := by omega
    by_cases hltF : N + 1 < d
    · have hlt : P.degree < F.degree := by
        rw [Polynomial.degree_eq_natDegree hP0,
          Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hMonic),
          hDegY, hdegP]
        exact Nat.cast_lt.mpr hltF
      rwa [Polynomial.modByMonic_eq_self_iff hMonic |>.mpr hlt]
    have hge : d ≤ N + 1 := by omega
    let T := Polynomial.monomial (N + 1 - d) P.leadingCoeff
    let P' := P - F * T
    have hmod : Polynomial.modByMonic P F = Polynomial.modByMonic P' F :=
      (Polynomial.div_modByMonic_unique (Polynomial.divByMonic P' F + T)
        (Polynomial.modByMonic P' F) hMonic
        ⟨by rw [mul_add, ← add_assoc, Polynomial.modByMonic_add_div]; simp [P'],
          Polynomial.degree_modByMonic_lt P' hMonic⟩).2
    have hTotFT : totalDeg (F * T) ≤ h := by
      have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have hlc_deg : (N + 1) + P.leadingCoeff.natDegree ≤ h := by
        have := (p1_totalDeg_le_iff P h).mp hPh (N + 1) (by rwa [← hdegP])
        simpa [Polynomial.leadingCoeff, hdegP] using this
      have hTotT : totalDeg T ≤ (N + 1 - d) + P.leadingCoeff.natDegree :=
        p1_totalDeg_monomial_le _ _
      have hmul := p1_totalDeg_mul_le F T
      omega
    have hTotP' : totalDeg P' ≤ h :=
      le_trans (p1_totalDeg_sub_le P (F * T)) (max_le hPh hTotFT)
    have hdegP' : P'.natDegree ≤ N := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hFT_coeff : ∀ r, (F * T).coeff r =
          if N + 1 - d ≤ r then P.leadingCoeff * F.coeff (r - (N + 1 - d)) else 0 := by
        intro r
        dsimp only [T]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm F, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', mul_ite, mul_zero]
      rw [Polynomial.coeff_sub, hFT_coeff j]
      by_cases hjeq : j = N + 1
      · subst hjeq
        have hle : N + 1 - d ≤ N + 1 := Nat.sub_le _ _
        have hsub : N + 1 - (N + 1 - d) = d := by omega
        have hFc : F.coeff d = 1 := by rw [← hDegY]; exact hMonic.leadingCoeff
        rw [ite_eq_left hle, hsub, hFc, mul_one, Polynomial.leadingCoeff, hdegP, sub_self]
      · have hjgt : P.natDegree < j := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt]
        split_ifs with hle
        · have hFgt : F.natDegree < j - (N + 1 - d) := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hFgt, mul_zero, sub_zero]
        · rw [sub_zero]
    rw [hmod]
    exact ih P' hdegP' hTotP'

private lemma p1_resultant_natDegree_le {R : Type*} [CommRing R]
    (F G : Polynomial (Polynomial R)) (d m : ℕ)
    (hTotF : totalDeg F ≤ d) (hTotG : totalDeg G ≤ m) :
    (F.resultant G d m).natDegree ≤ d * m := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine p1_natDegree_sum_le _ _ _ fun σ _ => ?_
  let M := Polynomial.sylvester F G d m
  have hsmul : (Equiv.Perm.sign σ • ∏ j : Fin (d + m), M (σ j) j).natDegree ≤
      (∏ j : Fin (d + m), M (σ j) j).natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk0 : (∏ j : Fin (d + m), M (σ j) j).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hk
    have hcoeff : (Equiv.Perm.sign σ • ∏ j : Fin (d + m), M (σ j) j).coeff k =
        Equiv.Perm.sign σ • ((∏ j : Fin (d + m), M (σ j) j).coeff k) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hcoeff, hk0, smul_zero]
  refine le_trans hsmul ?_
  by_cases hprod0 : (∏ j : Fin (d + m), M (σ j) j) = 0
  · simp [hprod0]
  have hall : ∀ j : Fin (d + m), M (σ j) j ≠ 0 := by
    intro j hj0
    exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
  have hentry : ∀ j : Fin (d + m),
      (σ j : ℕ) + (M (σ j) j).natDegree ≤ (j : ℕ) + if (j : ℕ) < d then m else 0 := by
    intro j
    have hjne := hall j
    induction j using Fin.addCases with
    | left j₁ =>
      have hj1lt : (Fin.castAdd m j₁ : ℕ) < d := by simp [j₁.isLt]
      rw [ite_eq_left hj1lt]
      have hdef : M (σ (Fin.castAdd m j₁)) (Fin.castAdd m j₁) =
          if (σ (Fin.castAdd m j₁) : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + m) then
            G.coeff ((σ (Fin.castAdd m j₁) : ℕ) - (j₁ : ℕ))
          else 0 := by
        simp [M, Polynomial.sylvester]
      rw [hdef] at hjne ⊢
      split_ifs at hjne ⊢ with hmem
      · have hGdeg := (p1_totalDeg_le_iff G m).mp hTotG _ hjne
        simp only [Set.mem_Icc] at hmem
        simp only [Fin.val_castAdd]
        omega
      · exact absurd rfl hjne
    | right j₂ =>
      have hj2nlt : ¬ ((Fin.natAdd d j₂ : ℕ) < d) := by simp
      rw [ite_eq_right hj2nlt]
      have hdef : M (σ (Fin.natAdd d j₂)) (Fin.natAdd d j₂) =
          if (σ (Fin.natAdd d j₂) : ℕ) ∈ Set.Icc (j₂ : ℕ) ((j₂ : ℕ) + d) then
            F.coeff ((σ (Fin.natAdd d j₂) : ℕ) - (j₂ : ℕ))
          else 0 := by
        simp [M, Polynomial.sylvester]
      rw [hdef] at hjne ⊢
      split_ifs at hjne ⊢ with hmem
      · have hFdeg := (p1_totalDeg_le_iff F d).mp hTotF _ hjne
        simp only [Set.mem_Icc] at hmem
        simp only [Fin.val_natAdd]
        omega
      · exact absurd rfl hjne
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hentry j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hperm : (∑ j : Fin (d + m), (σ j : ℕ)) = ∑ j : Fin (d + m), (j : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin (d + m) => (i : ℕ))
  have hite : (∑ j : Fin (d + m), if (j : ℕ) < d then m else 0) = d * m := by
    rw [Fin.sum_univ_add]
    have h2 : (∑ j₂ : Fin m, if (Fin.natAdd d j₂ : ℕ) < d then m else 0) = 0 := by
      simp
    have h1' : (∑ i : Fin d, if (Fin.castAdd m i : ℕ) < d then m else 0) = d * m := by
      simp
    rw [h1', h2, Nat.add_zero]
  rw [hperm, hite] at hsum
  have hdeg_sum : (∑ j : Fin (d + m), (M (σ j) j).natDegree) ≤ d * m := by omega
  exact le_trans (Polynomial.natDegree_prod_le Finset.univ (fun j => M (σ j) j)) hdeg_sum

private lemma p1_isUnit_of_liftBiv {k : Type*} [Field k]
    {P : Polynomial (Polynomial k)} (hU : IsUnit (liftBiv P)) : IsUnit P := by
  let K := AlgebraicClosure k
  let φ : Polynomial k →+* Polynomial K := Polynomial.mapRingHom (algebraMap k K)
  have hφ_inj : Function.Injective φ := Polynomial.map_injective _ (RingHom.injective _)
  rcases hU with ⟨u, hu⟩
  change (u : Polynomial (Polynomial K)) = P.map φ at hu
  have hmul1 : P.map φ * ↑u⁻¹ = 1 := by rw [← hu]; exact u.val_inv
  have hmap_ne : P.map φ ≠ 0 := left_ne_zero_of_mul_eq_one hmul1
  have hinv_ne : (↑u⁻¹ : Polynomial (Polynomial K)) ≠ 0 := right_ne_zero_of_mul_eq_one hmul1
  have hdegY0 : (P.map φ).natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hmul1
    rw [Polynomial.natDegree_mul hmap_ne hinv_ne, Polynomial.natDegree_one] at h
    omega
  have hPdegY0 : P.natDegree = 0 := by
    rwa [Polynomial.natDegree_map_eq_of_injective hφ_inj] at hdegY0
  have hPeqC : P = Polynomial.C (P.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hPdegY0
  have hmul0 : φ (P.coeff 0) * (↑u⁻¹ : Polynomial (Polynomial K)).coeff 0 = 1 := by
    have h := congrArg (fun Q => Q.coeff 0) hmul1
    simpa [Polynomial.mul_coeff_zero] using h
  have hc0_ne : φ (P.coeff 0) ≠ 0 := left_ne_zero_of_mul_eq_one hmul0
  have hv0_ne : (↑u⁻¹ : Polynomial (Polynomial K)).coeff 0 ≠ 0 :=
    right_ne_zero_of_mul_eq_one hmul0
  have hdegX0 : (φ (P.coeff 0)).natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hmul0
    rw [Polynomial.natDegree_mul hc0_ne hv0_ne, Polynomial.natDegree_one] at h
    omega
  have hP0degX0 : (P.coeff 0).natDegree = 0 := by
    change ((P.coeff 0).map (algebraMap k K)).natDegree = 0 at hdegX0
    rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)] at hdegX0
  have hP0eqC : P.coeff 0 = Polynomial.C ((P.coeff 0).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hP0degX0
  have hc_ne : (P.coeff 0).coeff 0 ≠ 0 := by
    intro h0
    apply hc0_ne
    rw [hP0eqC, h0, map_zero, map_zero]
  rw [hPeqC, hP0eqC]
  exact IsUnit.map (Polynomial.C.comp Polynomial.C) (IsUnit.mk0 _ hc_ne)

private lemma p1_irred_of_liftBiv {k : Type*} [Field k]
    {F : Polynomial (Polynomial k)} (hAbsIrred : Irreducible (liftBiv F)) :
    Irreducible F := by
  let φ : Polynomial k →+* Polynomial (AlgebraicClosure k) :=
    Polynomial.mapRingHom (algebraMap k (AlgebraicClosure k))
  have hlift_hom : ∀ A : Polynomial (Polynomial k), liftBiv A = Polynomial.mapRingHom φ A :=
    fun _ => rfl
  refine ⟨?_, ?_⟩
  · intro hU
    exact hAbsIrred.not_isUnit (by rw [hlift_hom]; exact IsUnit.map _ hU)
  · intro A B hAB
    have hAB' : liftBiv F = liftBiv A * liftBiv B := by
      simp only [hlift_hom, hAB, map_mul]
    rcases hAbsIrred.isUnit_or_isUnit hAB' with hUA | hUB
    · exact Or.inl (p1_isUnit_of_liftBiv hUA)
    · exact Or.inr (p1_isUnit_of_liftBiv hUB)

private lemma p1_resultant_ne_zero {k : Type*} [Field k]
    {F M : Polynomial (Polynomial k)} {d m : ℕ}
    (hMonic : F.Monic) (hDegY : F.natDegree = d)
    (hAbsIrred : Irreducible (liftBiv F))
    (hMdeg : M.natDegree ≤ m) (hndvd : ¬ (F ∣ M)) :
    F.resultant M d m ≠ 0 := by
  have hIrred : Irreducible F := p1_irred_of_liftBiv hAbsIrred
  let A := Polynomial k
  let E := FractionRing A
  have hinj : Function.Injective (algebraMap A E) := IsFractionRing.injective A E
  have hIrredE : Irreducible (F.map (algebraMap A E)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := E) hMonic).mp hIrred
  have hndvdE : ¬ (F.map (algebraMap A E) ∣ M.map (algebraMap A E)) := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hMonic.map (algebraMap A E)),
      ← Polynomial.map_modByMonic (algebraMap A E) hMonic,
      Polynomial.map_eq_zero_iff hinj,
      Polynomial.modByMonic_eq_zero_iff_dvd hMonic]
    exact hndvd
  have hcop : IsCoprime (F.map (algebraMap A E)) (M.map (algebraMap A E)) :=
    (Irreducible.coprime_iff_not_dvd hIrredE).mpr hndvdE
  have hresE_ne : (F.map (algebraMap A E)).resultant (M.map (algebraMap A E)) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at hresE_ne
  have hres_base : F.resultant M F.natDegree M.natDegree ≠ 0 :=
    fun h0 => hresE_ne (by simp [h0])
  rw [← hDegY, ← Nat.add_sub_cancel' hMdeg,
    Polynomial.resultant_add_right_deg F M F.natDegree M.natDegree (m - M.natDegree) le_rfl,
    Polynomial.coeff_natDegree, hMonic.leadingCoeff, one_pow, one_mul]
  exact hres_base

/-! ### Section 2: Power series Hensel lift, branch vanishing orders, and singular point bound -/

private lemma p1_mem_maxIdeal_pow_iff {k : Type*} [Field k]
    (f : PowerSeries k) (n : ℕ) :
    f ∈ ((IsLocalRing.maximalIdeal (PowerSeries k)) ^ n • ⊤ :
      Submodule (PowerSeries k) (PowerSeries k)) ↔
      ∀ i < n, PowerSeries.coeff i f = 0 := by
  change f ∈ ((IsLocalRing.maximalIdeal (PowerSeries k)) ^ n •
    (⊤ : Ideal (PowerSeries k)) : Ideal (PowerSeries k)) ↔ _
  rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one,
    PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

private lemma p1_powerSeries_isAdicComplete (k : Type*) [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) := by
  let I := IsLocalRing.maximalIdeal (PowerSeries k)
  have hHaus : IsHausdorff I (PowerSeries k) := by
    refine ⟨fun f hf => PowerSeries.ext fun i => ?_⟩
    have hmem : f ∈ (I ^ (i + 1) • ⊤ : Submodule (PowerSeries k) (PowerSeries k)) :=
      SModEq.zero.mp (hf (i + 1))
    simpa using (p1_mem_maxIdeal_pow_iff f (i + 1)).mp hmem i (Nat.lt_succ_self i)
  have hPrec : IsPrecomplete I (PowerSeries k) := by
    refine ⟨fun c hc => ⟨PowerSeries.mk (fun i => PowerSeries.coeff i (c (i + 1))), fun n => ?_⟩⟩
    rw [SModEq.sub_mem, p1_mem_maxIdeal_pow_iff]
    intro i hi
    have hmem : c (i + 1) - c n ∈
        (I ^ (i + 1) • ⊤ : Submodule (PowerSeries k) (PowerSeries k)) :=
      SModEq.sub_mem.mp (hc (Nat.succ_le_of_lt hi))
    have h0 := (p1_mem_maxIdeal_pow_iff _ (i + 1)).mp hmem i (Nat.lt_succ_self i)
    rw [map_sub] at h0 ⊢
    rw [PowerSeries.coeff_mk]
    exact neg_eq_zero.mp (by simpa [neg_sub] using h0)
  exact { toIsHausdorff := hHaus, toIsPrecomplete := hPrec }

private noncomputable def p1_shiftHom {k : Type*} [CommRing k] (x₀ : k) :
    Polynomial k →+* PowerSeries k :=
  Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C x₀ + PowerSeries.X)

private noncomputable def p1_evalBranch {k : Type*} [CommRing k]
    (x₀ : k) (y : PowerSeries k) :
    Polynomial (Polynomial k) →+* PowerSeries k :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (p1_shiftHom x₀))

private lemma p1_evalBranch_apply {k : Type*} [CommRing k]
    (x₀ : k) (y : PowerSeries k) (G : Polynomial (Polynomial k)) :
    p1_evalBranch x₀ y G = (G.map (p1_shiftHom x₀)).eval y := rfl

private lemma p1_constantCoeff_shiftHom {k : Type*} [CommRing k]
    (x₀ : k) (p : Polynomial k) :
    PowerSeries.constantCoeff (p1_shiftHom x₀ p) = p.eval x₀ := by
  have h : (PowerSeries.constantCoeff (R := k)).comp (p1_shiftHom x₀) =
      Polynomial.evalRingHom x₀ := by
    ext c
    · simp [p1_shiftHom]
    · simp [p1_shiftHom]
  exact RingHom.congr_fun h p

private lemma p1_constantCoeff_evalBranch {k : Type*} [CommRing k]
    (x₀ y₀ : k) (y : PowerSeries k) (hy : PowerSeries.constantCoeff y = y₀)
    (G : Polynomial (Polynomial k)) :
    PowerSeries.constantCoeff (p1_evalBranch x₀ y G) = evalBiv G x₀ y₀ := by
  have h : (PowerSeries.constantCoeff (R := k)).comp (p1_evalBranch x₀ y) =
      (Polynomial.evalRingHom y₀).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x₀)) := by
    apply Polynomial.ringHom_ext'
    · ext c
      · simp [p1_evalBranch, p1_shiftHom]
      · simp [p1_evalBranch, p1_shiftHom]
    · simp [p1_evalBranch, hy]
  exact RingHom.congr_fun h G

private lemma p1_lift_simple_root {k : Type*} [Field k]
    (F : Polynomial (Polynomial k)) (hMonic : F.Monic)
    (x₀ y₀ : k)
    (hF0 : evalBiv F x₀ y₀ = 0)
    (hFy : evalBiv (Polynomial.derivative F) x₀ y₀ ≠ 0) :
    ∃ y : PowerSeries k,
      p1_evalBranch x₀ y F = 0 ∧ PowerSeries.constantCoeff y = y₀ := by
  let I := IsLocalRing.maximalIdeal (PowerSeries k)
  have : IsAdicComplete I (PowerSeries k) := p1_powerSeries_isAdicComplete k
  have : HenselianRing (PowerSeries k) I := IsAdicComplete.henselianRing (PowerSeries k) I
  let A := F.map (p1_shiftHom x₀)
  have hA_monic : A.Monic := Polynomial.Monic.map (p1_shiftHom x₀) hMonic
  have ha₀_mem : A.eval (PowerSeries.C y₀) ∈ I := by
    dsimp only [I]
    rw [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker]
    have hcc := p1_constantCoeff_evalBranch x₀ y₀ (PowerSeries.C y₀)
      (PowerSeries.constantCoeff_C y₀) F
    rwa [p1_evalBranch_apply, hF0] at hcc
  have hderiv_unit : IsUnit (Ideal.Quotient.mk I (A.derivative.eval (PowerSeries.C y₀))) := by
    apply IsUnit.map (Ideal.Quotient.mk I)
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hAderiv : A.derivative = (Polynomial.derivative F).map (p1_shiftHom x₀) :=
      Polynomial.derivative_map F (p1_shiftHom x₀)
    rw [hAderiv]
    have hcc := p1_constantCoeff_evalBranch x₀ y₀ (PowerSeries.C y₀)
      (PowerSeries.constantCoeff_C y₀) (Polynomial.derivative F)
    rw [p1_evalBranch_apply] at hcc
    rw [hcc]
    exact IsUnit.mk0 _ hFy
  obtain ⟨y, hy_root, hy_mod⟩ :=
    HenselianRing.is_henselian A hA_monic (PowerSeries.C y₀) ha₀_mem hderiv_unit
  refine ⟨y, hy_root, ?_⟩
  dsimp only [I] at hy_mod
  rw [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker, map_sub,
    PowerSeries.constantCoeff_C, sub_eq_zero] at hy_mod
  exact hy_mod

private lemma p1_shiftHom_eq_coe_comp {k : Type*} [CommRing k]
    (x₀ : k) (p : Polynomial k) :
    p1_shiftHom x₀ p = ((p.comp (Polynomial.C x₀ + Polynomial.X) : Polynomial k) : PowerSeries k) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, Polynomial.add_comp, Polynomial.coe_add]
  | monomial n a =>
    simp [p1_shiftHom, ← Polynomial.C_mul_X_pow_eq_monomial]

private lemma p1_shiftHom_ne_zero {k : Type*} [Field k]
    (x₀ : k) {p : Polynomial k} (hp : p ≠ 0) :
    p1_shiftHom x₀ p ≠ 0 := by
  rw [p1_shiftHom_eq_coe_comp]
  intro h0
  have hq0 : p.comp (Polynomial.C x₀ + Polynomial.X) = 0 := by
    ext i
    have := congrArg (PowerSeries.coeff i) h0
    simpa [Polynomial.coeff_coe] using this
  have hback : (p.comp (Polynomial.C x₀ + Polynomial.X)).comp
      (Polynomial.X - Polynomial.C x₀) = p := by
    rw [Polynomial.comp_assoc]
    have hlin : (Polynomial.C x₀ + Polynomial.X).comp (Polynomial.X - Polynomial.C x₀) =
        Polynomial.X := by
      simp [Polynomial.add_comp]
    rw [hlin, Polynomial.comp_X]
  rw [hq0, Polynomial.zero_comp] at hback
  exact hp hback.symm

private lemma p1_X_sub_C_pow_dvd_of_shiftHom {k : Type*} [Field k]
    (x₀ : k) (p : Polynomial k) :
    (Polynomial.X - Polynomial.C x₀) ^ (p1_shiftHom x₀ p).order.toNat ∣ p := by
  let m := (p1_shiftHom x₀ p).order.toNat
  let q_poly := p.comp (Polynomial.C x₀ + Polynomial.X)
  have hXdvd : Polynomial.X ^ m ∣ q_poly := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    have hps := PowerSeries.coeff_of_lt_order_toNat (φ := p1_shiftHom x₀ p) i hi
    rw [p1_shiftHom_eq_coe_comp] at hps
    simpa [q_poly, Polynomial.coeff_coe] using hps
  rcases hXdvd with ⟨r_poly, hr⟩
  have hback : q_poly.comp (Polynomial.X - Polynomial.C x₀) = p := by
    dsimp only [q_poly]
    rw [Polynomial.comp_assoc]
    have hlin : (Polynomial.C x₀ + Polynomial.X).comp (Polynomial.X - Polynomial.C x₀) =
        Polynomial.X := by
      simp [Polynomial.add_comp]
    rw [hlin, Polynomial.comp_X]
  refine ⟨r_poly.comp (Polynomial.X - Polynomial.C x₀), ?_⟩
  conv_lhs => rw [← hback]
  rw [hr, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

private lemma p1_sum_exp_le_natDegree_of_pow_dvd {k : Type*} [Field k]
    (S : Finset k) (e : k → ℕ) (R : Polynomial k) (hR : R ≠ 0)
    (hdvd : ∀ x₀ ∈ S, (Polynomial.X - Polynomial.C x₀) ^ (e x₀) ∣ R) :
    ∑ x₀ ∈ S, e x₀ ≤ R.natDegree := by
  have hcop : Set.Pairwise (S : Set k)
      (fun x₁ x₂ => IsCoprime ((Polynomial.X - Polynomial.C x₁) ^ (e x₁))
        ((Polynomial.X - Polynomial.C x₂) ^ (e x₂))) := by
    intro x₁ _ x₂ _ hne
    apply IsCoprime.pow
    refine ⟨Polynomial.C (x₂ - x₁)⁻¹, -Polynomial.C (x₂ - x₁)⁻¹, ?_⟩
    have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsplit : Polynomial.X - Polynomial.C x₁ =
        (Polynomial.X - Polynomial.C x₂) + Polynomial.C (x₂ - x₁) := by
      rw [map_sub]; ring
    rw [hsplit, mul_add, ← Polynomial.C_mul, inv_mul_cancel₀ hsub, Polynomial.C_1]
    ring
  have hprod_dvd : (∏ x₀ ∈ S, (Polynomial.X - Polynomial.C x₀) ^ (e x₀)) ∣ R :=
    Finset.prod_dvd_of_coprime hcop hdvd
  have hmonic_fac : ∀ x₀ ∈ S, ((Polynomial.X - Polynomial.C x₀) ^ (e x₀)).Monic :=
    fun x₀ _ => Polynomial.Monic.pow (Polynomial.monic_X_sub_C x₀) (e x₀)
  have hdeg_prod : (∏ x₀ ∈ S, (Polynomial.X - Polynomial.C x₀) ^ (e x₀)).natDegree =
      ∑ x₀ ∈ S, e x₀ := by
    rw [Polynomial.natDegree_prod_of_monic S _ hmonic_fac]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C x₀),
      Polynomial.natDegree_X_sub_C, mul_one]
  rw [← hdeg_prod]
  exact Polynomial.natDegree_le_of_dvd hprod_dvd hR

private lemma p1_prod_X_sub_C_dvd_shifted {k : Type*} [Field k]
    (A : Polynomial (PowerSeries k))
    (S : Finset k) (y : k → PowerSeries k)
    (hroot : ∀ a ∈ S, A.eval (y a) = 0)
    (hcc : ∀ a ∈ S, PowerSeries.constantCoeff (y a) = a) :
    (∏ a ∈ S, (Polynomial.X - Polynomial.C (y a))) ∣ A := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert b S hb ih =>
    have ih' := ih (fun a ha => hroot a (Finset.mem_insert_of_mem ha))
      (fun a ha => hcc a (Finset.mem_insert_of_mem ha))
    rcases ih' with ⟨Q, hQ⟩
    have heval0 : A.eval (y b) = 0 := hroot b (Finset.mem_insert_self b S)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at heval0
    have hprod_ne : (∏ a ∈ S, (y b - y a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro a ha hsub0
      have hcca := hcc a (Finset.mem_insert_of_mem ha)
      have hccb := hcc b (Finset.mem_insert_self b S)
      have hcc_eq : b = a := by
        have := congrArg PowerSeries.constantCoeff hsub0
        rwa [map_sub, map_zero, hccb, hcca, sub_eq_zero] at this
      exact hb (hcc_eq ▸ ha)
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval0
    have hQ0 : Q.eval (y b) = 0 := (mul_eq_zero.mp heval0).resolve_left hprod_ne
    have hdvdQ : (Polynomial.X - Polynomial.C (y b)) ∣ Q :=
      Polynomial.dvd_iff_isRoot.mpr hQ0
    rcases hdvdQ with ⟨Q', hQ'⟩
    refine ⟨Q', ?_⟩
    rw [Finset.prod_insert hb, hQ, hQ']
    ring

private lemma p1_fiber_branch_orders_le {k : Type*} [Field k]
    {F M : Polynomial (Polynomial k)} {d m : ℕ}
    (hMonic : F.Monic) (hDegY : F.natDegree = d)
    (hMdeg : M.natDegree ≤ m)
    (x₀ : k)
    (hRne : p1_shiftHom x₀ (F.resultant M d m) ≠ 0)
    (S : Finset k) (y : k → PowerSeries k)
    (hroot : ∀ a ∈ S, p1_evalBranch x₀ (y a) F = 0)
    (hcc : ∀ a ∈ S, PowerSeries.constantCoeff (y a) = a) :
    (∀ a ∈ S, p1_evalBranch x₀ (y a) M ≠ 0) ∧
      ∑ a ∈ S, (p1_evalBranch x₀ (y a) M).order.toNat ≤
        (p1_shiftHom x₀ (F.resultant M d m)).order.toNat := by
  let A := F.map (p1_shiftHom x₀)
  let B := M.map (p1_shiftHom x₀)
  have hA_monic : A.Monic := Polynomial.Monic.map (p1_shiftHom x₀) hMonic
  have hA_deg : A.natDegree = d := by
    rw [Polynomial.Monic.natDegree_map hMonic (p1_shiftHom x₀), hDegY]
  have hB_deg : B.natDegree ≤ m := le_trans Polynomial.natDegree_map_le hMdeg
  obtain ⟨Q, hAQ⟩ := p1_prod_X_sub_C_dvd_shifted A S y hroot hcc
  let P_S := ∏ a ∈ S, (Polynomial.X - Polynomial.C (y a))
  have hPS_monic : P_S.Monic :=
    Polynomial.monic_prod_of_monic S _ (fun a _ => Polynomial.monic_X_sub_C (y a))
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, mul_zero] at hAQ
    exact Polynomial.Monic.ne_zero hA_monic hAQ
  have hd_eq : d = P_S.natDegree + Q.natDegree := by
    rw [← hA_deg, hAQ, Polynomial.Monic.natDegree_mul' hPS_monic hQ_ne]
  have hPS_res_gen : ∀ U : Finset k,
      (∏ a ∈ U, (Polynomial.X - Polynomial.C (y a))).resultant B
        (∏ a ∈ U, (Polynomial.X - Polynomial.C (y a))).natDegree m =
        ∏ a ∈ U, p1_evalBranch x₀ (y a) M := by
    classical
    intro U
    induction U using Finset.induction with
    | empty => simp
    | insert b T hb ih =>
      have hT_monic : (∏ a ∈ T, (Polynomial.X - Polynomial.C (y a))).Monic :=
        Polynomial.monic_prod_of_monic T _ (fun a _ => Polynomial.monic_X_sub_C (y a))
      rw [Finset.prod_insert hb,
        Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_sub_C (y b))
          (Polynomial.Monic.ne_zero hT_monic),
        Polynomial.resultant_mul_left _ _ B m hB_deg,
        Polynomial.natDegree_X_sub_C,
        Polynomial.resultant_X_sub_C_left B m (y b) hB_deg,
        ih, Finset.prod_insert hb, p1_evalBranch_apply]
  have hPS_res : P_S.resultant B P_S.natDegree m = ∏ a ∈ S, p1_evalBranch x₀ (y a) M :=
    hPS_res_gen S
  have hres_eq : p1_shiftHom x₀ (F.resultant M d m) =
      (∏ a ∈ S, p1_evalBranch x₀ (y a) M) * Q.resultant B Q.natDegree m := by
    rw [← Polynomial.resultant_map_map, hd_eq]
    change A.resultant B (P_S.natDegree + Q.natDegree) m = _
    rw [hAQ, Polynomial.resultant_mul_left P_S Q B m hB_deg, hPS_res]
  have hprod_ne : (∏ a ∈ S, p1_evalBranch x₀ (y a) M) ≠ 0 := by
    intro h0
    apply hRne
    rw [hres_eq, h0, zero_mul]
  have hall_ne : ∀ a ∈ S, p1_evalBranch x₀ (y a) M ≠ 0 := by
    intro a ha h0
    exact hprod_ne (Finset.prod_eq_zero ha h0)
  refine ⟨hall_ne, ?_⟩
  have hQres_ne : Q.resultant B Q.natDegree m ≠ 0 := by
    intro h0
    apply hRne
    rw [hres_eq, h0, mul_zero]
  have hord_le : (∏ a ∈ S, p1_evalBranch x₀ (y a) M).order ≤
      (p1_shiftHom x₀ (F.resultant M d m)).order := by
    rw [hres_eq, PowerSeries.order_mul]
    exact le_self_add
  rw [PowerSeries.order_prod] at hord_le
  have hsum_coe : ((∑ a ∈ S, (p1_evalBranch x₀ (y a) M).order.toNat : ℕ) : ℕ∞) =
      ∑ a ∈ S, (p1_evalBranch x₀ (y a) M).order := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha => PowerSeries.coe_toNat_order (hall_ne a ha)
  rw [← hsum_coe, ← PowerSeries.coe_toNat_order hRne] at hord_le
  exact_mod_cast hord_le

private lemma p1_derivY_props {q : ℕ} [Fact q.Prime]
    {F : Polynomial (Polynomial (ZMod q))} {d : ℕ}
    (hd : 1 ≤ d) (hdq : d < q)
    (hMonic : F.Monic) (hDegY : F.natDegree = d) (hTot : totalDeg F ≤ d) :
    (Polynomial.derivative F) ≠ 0 ∧
      (Polynomial.derivative F).natDegree = d - 1 ∧
      totalDeg (Polynomial.derivative F) ≤ d - 1 ∧
      ¬ (F ∣ Polynomial.derivative F) := by
  let Fy := Polynomial.derivative F
  have hd_cast_ne : (d : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcoeff_top : Fy.coeff (d - 1) = Polynomial.C (d : ZMod q) := by
    dsimp only [Fy]
    rw [Polynomial.coeff_derivative]
    have hsub : d - 1 + 1 = d := by omega
    rw [hsub, show F.coeff d = 1 by rw [← hDegY]; exact hMonic.leadingCoeff, one_mul]
    have hcast : ((d : ℕ) : Polynomial (ZMod q)) = Polynomial.C (d : ZMod q) := by simp
    rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel, hcast]
  have hFy_top_ne : Fy.coeff (d - 1) ≠ 0 := by
    rw [hcoeff_top]
    exact Polynomial.C_ne_zero.mpr hd_cast_ne
  have hFy_ne : Fy ≠ 0 := fun h0 => hFy_top_ne (by simp [h0])
  have hFy_le : Fy.natDegree ≤ d - 1 := by
    dsimp only [Fy]
    have h := Polynomial.natDegree_derivative_le F
    omega
  have hFy_deg : Fy.natDegree = d - 1 :=
    le_antisymm hFy_le (Polynomial.le_natDegree_of_ne_zero hFy_top_ne)
  have hFy_tot : totalDeg Fy ≤ d - 1 := by
    rw [p1_totalDeg_le_iff]
    intro j hj
    dsimp only [Fy] at hj ⊢
    rw [Polynomial.coeff_derivative] at hj ⊢
    have hFsucc_ne : F.coeff (j + 1) ≠ 0 := left_ne_zero_of_mul hj
    have h1 := (p1_totalDeg_le_iff F d).mp hTot (j + 1) hFsucc_ne
    have hcast : ((j : Polynomial (ZMod q)) + 1) = Polynomial.C ((j + 1 : ℕ) : ZMod q) := by
      simp
    have h2 : (F.coeff (j + 1) * ((j : Polynomial (ZMod q)) + 1)).natDegree ≤
        (F.coeff (j + 1)).natDegree := by
      rw [hcast, mul_comm]
      exact Polynomial.natDegree_C_mul_le _ _
    omega
  have hndvd : ¬ (F ∣ Fy) := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hFy_ne
    omega
  exact ⟨hFy_ne, hFy_deg, hFy_tot, hndvd⟩

private lemma p1_sing_pts_card_le
    {d : ℕ} (hd : 1 ≤ d)
    {q : ℕ} [Fact q.Prime] (hdq : d < q)
    {F : Polynomial (Polynomial (ZMod q))}
    (hMonic : F.Monic) (hDegY : F.natDegree = d) (hTot : totalDeg F ≤ d)
    (hAbsIrred : Irreducible (liftBiv F)) :
    ((Finset.univ : Finset (ZMod q × ZMod q)).filter
      (fun p => evalBiv F p.1 p.2 = 0 ∧
        evalBiv (Polynomial.derivative F) p.1 p.2 = 0)).card ≤ d ^ 2 * (d - 1) := by
  obtain ⟨_, hFy_deg, hFy_tot, hFy_ndvd⟩ := p1_derivY_props hd hdq hMonic hDegY hTot
  let Fy := Polynomial.derivative F
  let R_disc := F.resultant Fy d (d - 1)
  have hR_ne : R_disc ≠ 0 :=
    p1_resultant_ne_zero hMonic hDegY hAbsIrred (le_of_eq hFy_deg) hFy_ndvd
  have hR_deg : R_disc.natDegree ≤ d * (d - 1) :=
    p1_resultant_natDegree_le F Fy d (d - 1) hTot hFy_tot
  let BadX : Finset (ZMod q) := Finset.univ.filter (fun x₀ => R_disc.eval x₀ = 0)
  have hBadX_card : BadX.card ≤ d * (d - 1) := by
    have h1 : ∑ _x₀ ∈ BadX, (1 : ℕ) ≤ R_disc.natDegree := by
      refine p1_sum_exp_le_natDegree_of_pow_dvd BadX (fun _ => 1) R_disc hR_ne ?_
      intro x₀ hx₀
      rw [pow_one, Polynomial.dvd_iff_isRoot]
      exact (Finset.mem_filter.mp hx₀).2
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact le_trans h1 hR_deg
  let FiberY (x₀ : ZMod q) : Finset (ZMod q) :=
    Finset.univ.filter (fun y₀ => evalBiv F x₀ y₀ = 0)
  have hFiberY_card : ∀ x₀ : ZMod q, (FiberY x₀).card ≤ d := by
    intro x₀
    let f₀ := F.map (Polynomial.evalRingHom x₀)
    have hf₀_monic : f₀.Monic := Polynomial.Monic.map (Polynomial.evalRingHom x₀) hMonic
    have hf₀_deg : f₀.natDegree = d := by
      rw [Polynomial.Monic.natDegree_map hMonic (Polynomial.evalRingHom x₀), hDegY]
    have h1 : ∑ _y₀ ∈ FiberY x₀, (1 : ℕ) ≤ f₀.natDegree := by
      refine p1_sum_exp_le_natDegree_of_pow_dvd (FiberY x₀) (fun _ => 1) f₀
        (Polynomial.Monic.ne_zero hf₀_monic) ?_
      intro y₀ hy₀
      rw [pow_one, Polynomial.dvd_iff_isRoot]
      exact (Finset.mem_filter.mp hy₀).2
    rw [Finset.sum_const, smul_eq_mul, mul_one, hf₀_deg] at h1
    exact h1
  let SingPts := (Finset.univ : Finset (ZMod q × ZMod q)).filter
    (fun p => evalBiv F p.1 p.2 = 0 ∧ evalBiv Fy p.1 p.2 = 0)
  have hSing_sub : SingPts ⊆ BadX.biUnion
      (fun x₀ => (FiberY x₀).image (fun y₀ => (x₀, y₀))) := by
    intro ⟨x₀, y₀⟩ hp
    simp only [SingPts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_biUnion]
    refine ⟨x₀, ?_, Finset.mem_image.mpr ⟨y₀, ?_, rfl⟩⟩
    · simp only [BadX, Finset.mem_filter, Finset.mem_univ, true_and]
      have hres_map : R_disc.eval x₀ =
          (F.map (Polynomial.evalRingHom x₀)).resultant
            (Fy.map (Polynomial.evalRingHom x₀)) d (d - 1) := by
        change Polynomial.evalRingHom x₀ (F.resultant Fy d (d - 1)) = _
        rw [← Polynomial.resultant_map_map]
      rw [hres_map]
      let f₀ := F.map (Polynomial.evalRingHom x₀)
      let g₀ := Fy.map (Polynomial.evalRingHom x₀)
      have hf₀_monic : f₀.Monic := Polynomial.Monic.map (Polynomial.evalRingHom x₀) hMonic
      have hf₀_deg : f₀.natDegree = d := by
        rw [Polynomial.Monic.natDegree_map hMonic (Polynomial.evalRingHom x₀), hDegY]
      have hg₀_deg : g₀.natDegree ≤ d - 1 :=
        le_trans Polynomial.natDegree_map_le (le_of_eq hFy_deg)
      have hdvd : (Polynomial.X - Polynomial.C y₀) ∣ f₀ :=
        Polynomial.dvd_iff_isRoot.mpr hp.1
      rcases hdvd with ⟨q₀, hq₀⟩
      have hq₀_ne : q₀ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq₀
        exact Polynomial.Monic.ne_zero hf₀_monic hq₀
      have hd_split : d = (Polynomial.X - Polynomial.C y₀).natDegree + q₀.natDegree := by
        rw [← hf₀_deg, hq₀,
          Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_sub_C y₀) hq₀_ne]
      have hres_zero : f₀.resultant g₀ d (d - 1) =
          ((Polynomial.X - Polynomial.C y₀) * q₀).resultant g₀
            ((Polynomial.X - Polynomial.C y₀).natDegree + q₀.natDegree) (d - 1) := by
        rw [← hq₀, ← hd_split]
      change f₀.resultant g₀ d (d - 1) = 0
      rw [hres_zero, Polynomial.resultant_mul_left _ _ g₀ (d - 1) hg₀_deg,
        Polynomial.natDegree_X_sub_C,
        Polynomial.resultant_X_sub_C_left g₀ (d - 1) y₀ hg₀_deg]
      change evalBiv Fy x₀ y₀ * _ = 0
      rw [hp.2, zero_mul]
    · simp [FiberY, hp.1]
  calc
    SingPts.card ≤ (BadX.biUnion (fun x₀ => (FiberY x₀).image (fun y₀ => (x₀, y₀)))).card :=
      Finset.card_le_card hSing_sub
    _ ≤ BadX.card * d := by
      refine Finset.card_biUnion_le_card_mul BadX _ d (fun x₀ _ => ?_)
      exact le_trans Finset.card_image_le (hFiberY_card x₀)
    _ ≤ (d * (d - 1)) * d := Nat.mul_le_mul_right d hBadX_card
    _ = d ^ 2 * (d - 1) := by ring

/-! ### Section 3: Reduced monomial spaces, distinct branch orders, and auxiliary polynomial -/

private def p1_Idx (d h : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range d).biUnion (fun j => (Finset.range (h + 1 - j)).image (fun l => (j, l)))

private lemma p1_mem_Idx {d h : ℕ} (_hh : d - 1 ≤ h) {p : ℕ × ℕ} :
    p ∈ p1_Idx d h ↔ p.1 < d ∧ p.1 + p.2 ≤ h := by
  simp only [p1_Idx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, l, hl, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, h1, p.2, by omega, Prod.eta p⟩

private lemma p1_two_mul_card_Idx {d h : ℕ} (_hd : 1 ≤ d) (hh : d - 1 ≤ h) :
    2 * ((p1_Idx d h).card : ℤ) =
      2 * (d : ℤ) * (h : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range d) : Set ℕ)
      (fun j => (Finset.range (h + 1 - j)).image (fun l => (j, l))) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨l₁, _, rfl⟩
    rcases hp₂ with ⟨l₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hcard : (p1_Idx d h).card = ∑ j ∈ Finset.range d, (h + 1 - j) := by
    dsimp only [p1_Idx]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2),
      Finset.card_range]
  rw [hcard, Nat.cast_sum]
  have hcast_sum : (∑ j ∈ Finset.range d, ((h + 1 - j : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range d, ((h : ℤ) + 1 - (j : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < d := Finset.mem_range.mp hj
    have hjle : j ≤ h + 1 := by omega
    rw [Nat.cast_sub hjle, Nat.cast_add, Nat.cast_one]
  rw [hcast_sum]
  have hgen : ∀ m : ℕ,
      2 * (∑ j ∈ Finset.range m, ((h : ℤ) + 1 - (j : ℤ))) =
        2 * (m : ℤ) * (h : ℤ) + 3 * (m : ℤ) - (m : ℤ) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  exact hgen d

private noncomputable def p1_mono (R : Type*) [Semiring R] (p : ℕ × ℕ) :
    Polynomial (Polynomial R) :=
  Polynomial.monomial p.1 (Polynomial.monomial p.2 1)

private lemma p1_sum_coeff {R ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Polynomial.coeff_add, ih, Finset.sum_insert has]

private lemma p1_totalDeg_mono_le {R : Type*} [Semiring R] {d h : ℕ}
    (hh : d - 1 ≤ h) {p : ℕ × ℕ} (hp : p ∈ p1_Idx d h) :
    totalDeg (p1_mono R p) ≤ h := by
  have hp' := (p1_mem_Idx hh).mp hp
  dsimp only [p1_mono]
  have h1 := p1_totalDeg_monomial_le p.1 (Polynomial.monomial p.2 (1 : R))
  have h2 : (Polynomial.monomial p.2 (1 : R)).natDegree ≤ p.2 :=
    Polynomial.natDegree_monomial_le (1 : R)
  omega

private noncomputable def p1_linComb {k : Type*} [CommRing k] {d h : ℕ}
    (u : p1_Idx d h → k) : Polynomial (Polynomial k) :=
  ∑ p : p1_Idx d h, Polynomial.C (Polynomial.C (u p)) * p1_mono k p.1

private lemma p1_linComb_eq_sum_monomial {k : Type*} [CommRing k] {d h : ℕ}
    (u : p1_Idx d h → k) :
    p1_linComb u =
      ∑ p : p1_Idx d h, Polynomial.monomial p.1.1 (Polynomial.monomial p.1.2 (u p)) := by
  dsimp only [p1_linComb, p1_mono]
  refine Finset.sum_congr rfl fun p _ => ?_
  ext j l
  simp [Polynomial.coeff_monomial]

private lemma p1_coeff_linComb {k : Type*} [CommRing k] {d h : ℕ}
    (u : p1_Idx d h → k) (p : p1_Idx d h) :
    ((p1_linComb u).coeff p.1.1).coeff p.1.2 = u p := by
  rw [p1_linComb_eq_sum_monomial, p1_sum_coeff, p1_sum_coeff, Finset.sum_eq_single p]
  · simp [Polynomial.coeff_monomial]
  · intro q _ hqp
    by_cases h1 : q.1.1 = p.1.1
    · by_cases h2 : q.1.2 = p.1.2
      · exfalso
        apply hqp
        ext1
        exact Prod.ext h1 h2
      · simp [Polynomial.coeff_monomial, h1, h2]
    · simp [Polynomial.coeff_monomial, h1]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

private lemma p1_totalDeg_linComb_le {k : Type*} [CommRing k] {d h : ℕ}
    (hh : d - 1 ≤ h) (u : p1_Idx d h → k) :
    totalDeg (p1_linComb u) ≤ h := by
  dsimp only [p1_linComb]
  refine p1_totalDeg_sum_le _ _ h fun p _ => ?_
  exact le_trans (p1_totalDeg_smul_le (u p) _) (p1_totalDeg_mono_le hh p.2)

private lemma p1_natDegree_linComb_lt {k : Type*} [CommRing k] {d h : ℕ}
    (hd : 1 ≤ d) (hh : d - 1 ≤ h) (u : p1_Idx d h → k) :
    (p1_linComb u).natDegree < d := by
  rw [p1_linComb_eq_sum_monomial]
  refine lt_of_le_of_lt (p1_natDegree_sum_le _ _ (d - 1) fun p _ => ?_) (by omega)
  have hp := ((p1_mem_Idx hh).mp p.2).1
  have hdeg : (Polynomial.monomial p.1.1 (Polynomial.monomial p.1.2 (u p))).natDegree ≤ p.1.1 :=
    Polynomial.natDegree_monomial_le _
  omega

private lemma p1_dvd_linComb_iff {k : Type*} [Field k]
    {F : Polynomial (Polynomial k)} {d h : ℕ}
    (hd : 1 ≤ d) (hh : d - 1 ≤ h)
    (_hMonic : F.Monic) (hDegY : F.natDegree = d)
    (u : p1_Idx d h → k) :
    F ∣ p1_linComb u ↔ u = 0 := by
  constructor
  · intro hdvd
    by_cases h0 : p1_linComb u = 0
    · ext p
      have := p1_coeff_linComb u p
      simpa [h0] using this.symm
    · have hle := Polynomial.natDegree_le_of_dvd hdvd h0
      have hlt := p1_natDegree_linComb_lt hd hh u
      omega
  · rintro rfl
    have h0 : p1_linComb (0 : p1_Idx d h → k) = 0 := by
      simp [p1_linComb]
    rw [h0]
    exact dvd_zero F

private lemma p1_modByMonic_eq_zero_of_Idx_coeffs {k : Type*} [Field k]
    {F P : Polynomial (Polynomial k)} {d h : ℕ}
    (hd : 1 ≤ d) (hh : d - 1 ≤ h)
    (hMonic : F.Monic) (hDegY : F.natDegree = d) (hTotF : totalDeg F ≤ d)
    (hTotP : totalDeg P ≤ h)
    (hcoeffs : ∀ p : p1_Idx d h, ((Polynomial.modByMonic P F).coeff p.1.1).coeff p.1.2 = 0) :
    F ∣ P := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hMonic]
  let R := Polynomial.modByMonic P F
  change R = 0
  have hTotR : totalDeg R ≤ h :=
    p1_modByMonic_totalDeg_le hMonic hDegY hd hTotF P h hTotP
  ext j l
  simp only [Polynomial.coeff_zero]
  by_cases hR0 : R = 0
  · simp [hR0]
  have hRdeg : R.natDegree < d := by
    have hlt : R.degree < F.degree := Polynomial.degree_modByMonic_lt P hMonic
    rw [Polynomial.degree_eq_natDegree hR0,
      Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hMonic), hDegY] at hlt
    exact_mod_cast hlt
  by_cases hjd : d ≤ j
  · have hRj0 : R.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hRj0]
  by_cases hRj0 : R.coeff j = 0
  · simp [hRj0]
  have hjl_deg := (p1_totalDeg_le_iff R h).mp hTotR j hRj0
  by_cases hjl : j + l ≤ h
  · have hmem : (j, l) ∈ p1_Idx d h := (p1_mem_Idx hh).mpr ⟨by omega, hjl⟩
    exact hcoeffs ⟨(j, l), hmem⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma p1_exists_distinct_orders {k : Type*} [Field k] :
    ∀ (n : ℕ) (θ : (Fin n → k) →ₗ[k] PowerSeries k),
      Function.Injective θ →
      ∃ v : Fin n → (Fin n → k),
        (∀ i : Fin n, θ (v i) ≠ 0) ∧
        Function.Injective (fun i : Fin n => (θ (v i)).order) := by
  intro n
  induction n with
  | zero =>
    intro θ _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro θ hθ
    classical
    let e₀ : Fin (n + 1) → k := Pi.single 0 1
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [e₀] at this
    have hθe₀_ne : θ e₀ ≠ 0 := fun h0 => he₀_ne (hθ (by rw [h0, map_zero]))
    have hex : ∃ d : ℕ, ∃ u : Fin (n + 1) → k, u ≠ 0 ∧ (θ u).order = (d : ℕ∞) :=
      ⟨(θ e₀).order.toNat, e₀, he₀_ne, (PowerSeries.coe_toNat_order hθe₀_ne).symm⟩
    let d₀ : ℕ := Nat.find hex
    obtain ⟨u₀, hu₀_ne, hu₀_ord⟩ := Nat.find_spec hex
    have hθu₀_ne : θ u₀ ≠ 0 := fun h0 => hu₀_ne (hθ (by rw [h0, map_zero]))
    have hmin : ∀ u : Fin (n + 1) → k, u ≠ 0 → (d₀ : ℕ∞) ≤ (θ u).order := by
      intro u hu
      have hθu : θ u ≠ 0 := fun h0 => hu (hθ (by rw [h0, map_zero]))
      have hle : d₀ ≤ (θ u).order.toNat :=
        Nat.find_min' hex ⟨u, hu, (PowerSeries.coe_toNat_order hθu).symm⟩
      rw [← PowerSeries.coe_toNat_order hθu]
      exact_mod_cast hle
    have hc₀_ne : PowerSeries.coeff d₀ (θ u₀) ≠ 0 :=
      (PowerSeries.order_eq_nat.mp hu₀_ord).1
    obtain ⟨p, hup_ne⟩ : ∃ p : Fin (n + 1), u₀ p ≠ 0 := by
      by_contra! hall
      exact hu₀_ne (funext hall)
    let ι : (Fin n → k) →ₗ[k] (Fin (n + 1) → k) :=
      { toFun := fun x => ∑ i : Fin n, x i • Pi.single (p.succAbove i) (1 : k)
        map_add' := fun x y => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have hι_at_p : ∀ x : Fin n → k, ι x p = 0 := by
      intro x
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.single_eq_of_ne (Fin.succAbove_ne p i).symm, mul_zero]
    have hι_inj : Function.Injective ι := by
      intro x y hxy
      ext i₀
      have hval := congrFun hxy (p.succAbove i₀)
      have heval : ∀ z : Fin n → k, ι z (p.succAbove i₀) = z i₀ := by
        intro z
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi
          have hne : p.succAbove i ≠ p.succAbove i₀ :=
            (Fin.succAbove_right_injective).ne hi
          rw [Pi.single_eq_of_ne hne.symm, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i₀) h
      rwa [heval x, heval y] at hval
    let c₀_inv : k := (PowerSeries.coeff d₀ (θ u₀))⁻¹
    let ι' : (Fin n → k) →ₗ[k] (Fin (n + 1) → k) :=
      ι - (c₀_inv • ((PowerSeries.coeff d₀).comp (θ.comp ι))).smulRight u₀
    have hι'_apply : ∀ x : Fin n → k,
        ι' x = ι x - (c₀_inv * PowerSeries.coeff d₀ (θ (ι x))) • u₀ := by
      intro x
      rfl
    have hι'_inj : Function.Injective ι' := by
      intro x y hxy
      have hsub0 : ι' (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hp0 := congrFun hsub0 p
      rw [hι'_apply] at hp0
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, hι_at_p, zero_sub,
        neg_eq_zero, smul_eq_mul] at hp0
      have hsc0 : c₀_inv * PowerSeries.coeff d₀ (θ (ι (x - y))) = 0 :=
        (mul_eq_zero.mp hp0).resolve_right hup_ne
      have hι0 : ι (x - y) = 0 := by
        have := hsub0
        rw [hι'_apply, hsc0, zero_smul, sub_zero] at this
        exact this
      have hxy0 : x - y = 0 := hι_inj (by rw [hι0, map_zero])
      exact sub_eq_zero.mp hxy0
    let θ' : (Fin n → k) →ₗ[k] PowerSeries k := θ.comp ι'
    have hθ'_inj : Function.Injective θ' := hθ.comp hι'_inj
    have hθ'_ord_gt : ∀ x : Fin n → k, x ≠ 0 → (d₀ : ℕ∞) < (θ' x).order := by
      intro x hx
      have hι'x_ne : ι' x ≠ 0 := fun h0 => hx (hι'_inj (by rw [h0, map_zero]))
      have hle : (d₀ : ℕ∞) ≤ (θ' x).order := hmin (ι' x) hι'x_ne
      have hcoeff0 : PowerSeries.coeff d₀ (θ' x) = 0 := by
        change PowerSeries.coeff d₀ (θ (ι' x)) = 0
        rw [hι'_apply, map_sub, map_smul, map_sub, LinearMap.map_smul, smul_eq_mul]
        dsimp only [c₀_inv]
        rw [mul_comm _ (PowerSeries.coeff d₀ (θ (ι x))), mul_assoc,
          inv_mul_cancel₀ hc₀_ne, mul_one, sub_self]
      have hne_ord : (θ' x).order ≠ (d₀ : ℕ∞) := by
        intro heq
        exact (PowerSeries.order_eq_nat.mp heq).1 hcoeff0
      exact lt_of_le_of_ne hle hne_ord.symm
    obtain ⟨v', hv'_ne, hv'_inj⟩ := ih θ' hθ'_inj
    have hv'_ne_vec : ∀ i : Fin n, v' i ≠ 0 := by
      intro i h0
      exact hv'_ne i (by rw [h0, map_zero])
    let v : Fin (n + 1) → (Fin (n + 1) → k) := Fin.cases u₀ (fun i => ι' (v' i))
    refine ⟨v, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hθu₀_ne
      · intro j
        exact hv'_ne j
    · intro i₁ i₂
      refine Fin.cases ?_ (fun j₁ => ?_) i₁
      · refine Fin.cases (fun _ => rfl) (fun j₂ heq => ?_) i₂
        change (θ u₀).order = (θ' (v' j₂)).order at heq
        have hgt := hθ'_ord_gt (v' j₂) (hv'_ne_vec j₂)
        rw [hu₀_ord] at heq
        exact absurd heq (ne_of_lt hgt)
      · refine Fin.cases (fun heq => ?_) (fun j₂ heq => ?_) i₂
        · change (θ' (v' j₁)).order = (θ u₀).order at heq
          have hgt := hθ'_ord_gt (v' j₁) (hv'_ne_vec j₁)
          rw [hu₀_ord] at heq
          exact absurd heq.symm (ne_of_lt hgt)
        · change (θ' (v' j₁)).order = (θ' (v' j₂)).order at heq
          exact congrArg Fin.succ (hv'_inj heq)

private lemma p1_sum_ne_zero_of_distinct_orders {k ι : Type*} [Field k]
    (S : Finset ι) (hS : S.Nonempty) (T : ι → PowerSeries k)
    (hT_ne : ∀ i ∈ S, T i ≠ 0)
    (hT_inj : Set.InjOn (fun i => (T i).order.toNat) (S : Set ι)) :
    ∑ i ∈ S, T i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i => (T i).order.toNat) hS
  let m₀ := (T i₀).order.toNat
  intro hsum0
  have hcoeff := congrArg (PowerSeries.coeff m₀) hsum0
  rw [map_sum, map_zero, Finset.sum_eq_single i₀] at hcoeff
  · exact PowerSeries.coeff_order (hT_ne i₀ hi₀) hcoeff
  · intro i hi hne
    have hle : m₀ ≤ (T i).order.toNat := hmin i hi
    have hne_ord : (T i).order.toNat ≠ m₀ :=
      fun heq => hne (hT_inj hi hi₀ heq)
    exact PowerSeries.coeff_of_lt_order_toNat m₀ (lt_of_le_of_ne hle hne_ord.symm)
  · intro hnot
    exact absurd hi₀ hnot

private lemma p1_exists_aux_family
    {d : ℕ} (hd : 1 ≤ d)
    {q : ℕ} [Fact q.Prime]
    {a b : ℕ} (ha : d - 1 ≤ a) (hb : d - 1 ≤ b) (hdaq : d * a < q)
    {F : Polynomial (Polynomial (ZMod q))}
    (hMonic : F.Monic) (hDegY : F.natDegree = d) (hTot : totalDeg F ≤ d)
    (hAbsIrred : Irreducible (liftBiv F))
    (x_star y_star : ZMod q)
    (y_br : PowerSeries (ZMod q))
    (hbr_root : p1_evalBranch x_star y_br F = 0)
    (hbr_cc : PowerSeries.constantCoeff y_br = y_star) :
    ∃ f : Fin (p1_Idx d a).card → Polynomial (Polynomial (ZMod q)),
      (∀ i, totalDeg (f i) ≤ a) ∧
      ∀ c : Fin (p1_Idx d a).card × p1_Idx d b → ZMod q, c ≠ 0 →
        let Psi := ∑ i : Fin (p1_Idx d a).card, ∑ j : p1_Idx d b,
          Polynomial.C (Polynomial.C (c (i, j))) * (f i * (p1_mono (ZMod q) j.1) ^ q)
        totalDeg Psi ≤ a + q * b ∧ ¬ (F ∣ Psi) := by
  classical
  let Na := (p1_Idx d a).card
  let ea : Fin Na ≃ p1_Idx d a := (p1_Idx d a).equivFin.symm
  let β := p1_evalBranch x_star y_br
  have hβ_ne_of_ndvd : ∀ {M : Polynomial (Polynomial (ZMod q))} {m : ℕ},
      totalDeg M ≤ m → ¬ (F ∣ M) →
      β M ≠ 0 ∧ (β M).order.toNat ≤ d * m := by
    intro M m hMtot hMndvd
    have hMdeg : M.natDegree ≤ m := le_trans (p1_natDegree_le_totalDeg M) hMtot
    have hRne0 : F.resultant M d m ≠ 0 :=
      p1_resultant_ne_zero hMonic hDegY hAbsIrred hMdeg hMndvd
    have hRshift_ne : p1_shiftHom x_star (F.resultant M d m) ≠ 0 :=
      p1_shiftHom_ne_zero x_star hRne0
    have hfib := p1_fiber_branch_orders_le hMonic hDegY hMdeg x_star hRshift_ne
      {y_star} (fun _ => y_br)
      (fun _ _ => hbr_root)
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hbr_cc)
    have hne : β M ≠ 0 := hfib.1 y_star (Finset.mem_singleton_self y_star)
    have hord1 : (β M).order.toNat ≤
        (p1_shiftHom x_star (F.resultant M d m)).order.toNat := by
      simpa using hfib.2
    have hord2 : (p1_shiftHom x_star (F.resultant M d m)).order.toNat ≤
        (F.resultant M d m).natDegree := by
      have h1 := p1_sum_exp_le_natDegree_of_pow_dvd {x_star}
        (fun x₀ => (p1_shiftHom x₀ (F.resultant M d m)).order.toNat)
        (F.resultant M d m) hRne0
        (fun x₀ _ => p1_X_sub_C_pow_dvd_of_shiftHom x₀ _)
      simpa using h1
    have hord3 : (F.resultant M d m).natDegree ≤ d * m :=
      p1_resultant_natDegree_le F M d m hTot hMtot
    exact ⟨hne, le_trans hord1 (le_trans hord2 hord3)⟩
  let θ : (Fin Na → ZMod q) →ₗ[ZMod q] PowerSeries (ZMod q) :=
    { toFun := fun w => β (p1_linComb (w ∘ ea.symm))
      map_add' := fun w₁ w₂ => by
        have hlin : p1_linComb ((w₁ + w₂) ∘ ea.symm) =
            p1_linComb (w₁ ∘ ea.symm) + p1_linComb (w₂ ∘ ea.symm) := by
          simp only [p1_linComb, Pi.add_apply, Function.comp_apply, map_add, add_mul,
            Finset.sum_add_distrib]
        rw [hlin, map_add]
      map_smul' := fun r w => by
        have hlin : p1_linComb ((r • w) ∘ ea.symm) =
            Polynomial.C (Polynomial.C r) * p1_linComb (w ∘ ea.symm) := by
          simp only [p1_linComb, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
            map_mul, Finset.mul_sum, mul_assoc]
        rw [hlin, map_mul, RingHom.id_apply]
        have hβC : β (Polynomial.C (Polynomial.C r)) = PowerSeries.C r := by
          simp [β, p1_evalBranch, p1_shiftHom]
        rw [hβC, ← PowerSeries.smul_eq_C_mul] }
  have hθ_inj : Function.Injective θ := by
    intro w₁ w₂ hw
    by_contra hne
    have hsub_ne : (w₁ - w₂) ∘ ea.symm ≠ 0 := by
      intro h0
      apply hne
      ext i
      have := congrFun h0 (ea i)
      simpa [sub_eq_zero] using this
    have hndvd : ¬ (F ∣ p1_linComb ((w₁ - w₂) ∘ ea.symm)) := by
      rwa [p1_dvd_linComb_iff hd ha hMonic hDegY]
    have hβ_ne := (hβ_ne_of_ndvd (p1_totalDeg_linComb_le ha _) hndvd).1
    have hθ0 : θ (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
    exact hβ_ne hθ0
  obtain ⟨v, hv_ne, hv_inj⟩ := p1_exists_distinct_orders Na θ hθ_inj
  let f : Fin Na → Polynomial (Polynomial (ZMod q)) :=
    fun i => p1_linComb ((v i) ∘ ea.symm)
  have hf_tot : ∀ i, totalDeg (f i) ≤ a := fun i => p1_totalDeg_linComb_le ha _
  have hf_ord_lt : ∀ i, (β (f i)).order.toNat < q := by
    intro i
    have hv_vec_ne : (v i) ∘ ea.symm ≠ 0 := by
      intro h0
      apply hv_ne i
      change β (p1_linComb ((v i) ∘ ea.symm)) = 0
      rw [h0]
      simp [p1_linComb]
    have hndvd : ¬ (F ∣ f i) :=
      (p1_dvd_linComb_iff hd ha hMonic hDegY _).not.mpr hv_vec_ne
    have hle := (hβ_ne_of_ndvd (hf_tot i) hndvd).2
    exact lt_of_le_of_lt hle hdaq
  refine ⟨f, hf_tot, ?_⟩
  intro c hc_ne
  dsimp only
  let Psi := ∑ i : Fin Na, ∑ j : p1_Idx d b,
    Polynomial.C (Polynomial.C (c (i, j))) * (f i * (p1_mono (ZMod q) j.1) ^ q)
  have hPsi_tot : totalDeg Psi ≤ a + q * b := by
    refine p1_totalDeg_sum_le _ _ (a + q * b) fun i _ => ?_
    refine p1_totalDeg_sum_le _ _ (a + q * b) fun j _ => ?_
    refine le_trans (p1_totalDeg_smul_le _ _) ?_
    refine le_trans (p1_totalDeg_mul_le _ _) ?_
    exact Nat.add_le_add (hf_tot i)
      (le_trans (p1_totalDeg_pow_le _ q) (Nat.mul_le_mul_left q (p1_totalDeg_mono_le hb j.2)))
  refine ⟨hPsi_tot, ?_⟩
  intro hdvd_Psi
  have hβPsi0 : β Psi = 0 := by
    rcases hdvd_Psi with ⟨Q, hQ⟩
    change Psi = F * Q at hQ
    rw [hQ, map_mul, hbr_root, zero_mul]
  have hchar : CharP (PowerSeries (ZMod q)) q :=
    ⟨fun n => by
      rw [← map_natCast PowerSeries.C, ← ZMod.natCast_eq_zero_iff]
      exact ⟨fun h => by simpa using congrArg PowerSeries.constantCoeff h,
        fun h => by simp [h]⟩⟩
  let H : Fin Na → PowerSeries (ZMod q) :=
    fun i => β (p1_linComb (fun j : p1_Idx d b => c (i, j)))
  have hβPsi_eq : β Psi = ∑ i : Fin Na, β (f i) * (H i) ^ q := by
    dsimp only [Psi]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    have hH_pow : (H i) ^ q =
        ∑ j : p1_Idx d b,
          β (Polynomial.C (Polynomial.C (c (i, j)))) * (β (p1_mono (ZMod q) j.1)) ^ q := by
      dsimp only [H, p1_linComb]
      rw [map_sum, sum_pow_char]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_pow]
      have hβC : β (Polynomial.C (Polynomial.C (c (i, j)))) = PowerSeries.C (c (i, j)) := by
        simp [β, p1_evalBranch, p1_shiftHom]
      rw [hβC, ← map_pow, ZMod.pow_card]
    rw [hH_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_pow]
    ring
  let Snz : Finset (Fin Na) := Finset.univ.filter (fun i => H i ≠ 0)
  obtain ⟨ij₀, hij₀⟩ : ∃ ij : Fin Na × p1_Idx d b, c ij ≠ 0 := by
    by_contra! hall
    exact hc_ne (funext hall)
  have hSnz_ne : Snz.Nonempty := by
    refine ⟨ij₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hu_ne : (fun j : p1_Idx d b => c (ij₀.1, j)) ≠ 0 := by
      intro h0
      exact hij₀ (congrFun h0 ij₀.2)
    have hndvd : ¬ (F ∣ p1_linComb (fun j : p1_Idx d b => c (ij₀.1, j))) :=
      (p1_dvd_linComb_iff hd hb hMonic hDegY _).not.mpr hu_ne
    exact (hβ_ne_of_ndvd (p1_totalDeg_linComb_le hb _) hndvd).1
  have hsum_Snz : β Psi = ∑ i ∈ Snz, β (f i) * (H i) ^ q := by
    rw [hβPsi_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin Na => H i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin Na => ¬ H i ≠ 0),
        β (f i) * (H i) ^ q = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hHi0 : H i = 0 := Classical.not_not.mp (Finset.mem_filter.mp hi).2
      have hq_ne : q ≠ 0 := (Fact.out : q.Prime).ne_zero
      rw [hHi0, zero_pow hq_ne, mul_zero]
    rw [hzero, add_zero]
  have hT_ne : ∀ i ∈ Snz, β (f i) * (H i) ^ q ≠ 0 := by
    intro i hi
    have hHi : H i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact mul_ne_zero (hv_ne i) (pow_ne_zero q hHi)
  have hT_inj : Set.InjOn (fun i : Fin Na => (β (f i) * (H i) ^ q).order.toNat)
      (Snz : Set (Fin Na)) := by
    intro i₁ hi₁ i₂ hi₂ hord_eq
    have hHi₁ : H i₁ ≠ 0 := (Finset.mem_filter.mp hi₁).2
    have hHi₂ : H i₂ ≠ 0 := (Finset.mem_filter.mp hi₂).2
    have hord_calc : ∀ i : Fin Na, H i ≠ 0 →
        (β (f i) * (H i) ^ q).order.toNat =
          (β (f i)).order.toNat + q * (H i).order.toNat := by
      intro i hHi
      have hβfi_ne : β (f i) ≠ 0 := hv_ne i
      have h1 : (β (f i) * (H i) ^ q).order =
          (β (f i)).order + q • (H i).order := by
        rw [PowerSeries.order_mul, PowerSeries.order_pow]
      have h2 : (((β (f i)).order.toNat + q * (H i).order.toNat : ℕ) : ℕ∞) =
          (β (f i)).order + q • (H i).order := by
        rw [Nat.cast_add, Nat.cast_mul, PowerSeries.coe_toNat_order hβfi_ne,
          PowerSeries.coe_toNat_order hHi, nsmul_eq_mul]
      have h3 : (((β (f i) * (H i) ^ q).order.toNat : ℕ) : ℕ∞) =
          (((β (f i)).order.toNat + q * (H i).order.toNat : ℕ) : ℕ∞) := by
        rw [PowerSeries.coe_toNat_order (mul_ne_zero hβfi_ne (pow_ne_zero q hHi)), h1, h2]
      exact Nat.cast_injective h3
    dsimp only at hord_eq
    rw [hord_calc i₁ hHi₁, hord_calc i₂ hHi₂] at hord_eq
    have hlt₁ : (β (f i₁)).order.toNat < q := hf_ord_lt i₁
    have hlt₂ : (β (f i₂)).order.toNat < q := hf_ord_lt i₂
    have hmod : (β (f i₁)).order.toNat = (β (f i₂)).order.toNat := by
      rcases lt_trichotomy (H i₁).order.toNat (H i₂).order.toNat with hlt | heqH | hgt
      · have hmul : q * ((H i₁).order.toNat + 1) ≤ q * (H i₂).order.toNat :=
          Nat.mul_le_mul_left q hlt
        nlinarith
      · rw [heqH] at hord_eq
        omega
      · have hmul : q * ((H i₂).order.toNat + 1) ≤ q * (H i₁).order.toNat :=
          Nat.mul_le_mul_left q hgt
        nlinarith
    have hβ₁ : β (f i₁) ≠ 0 := hv_ne i₁
    have hβ₂ : β (f i₂) ≠ 0 := hv_ne i₂
    have hord_enat : (θ (v i₁)).order = (θ (v i₂)).order := by
      change (β (f i₁)).order = (β (f i₂)).order
      rw [← PowerSeries.coe_toNat_order hβ₁, ← PowerSeries.coe_toNat_order hβ₂, hmod]
    exact hv_inj hord_enat
  have hSnz_sum_ne := p1_sum_ne_zero_of_distinct_orders Snz hSnz_ne
    (fun i => β (f i) * (H i) ^ q) hT_ne hT_inj
  rw [hsum_Snz] at hβPsi0
  exact hSnz_sum_ne hβPsi0

/-! ### Section 4: Differential operator `p1_D0`, recurrence `p1_Q`, and Stepanov upper bound -/

private noncomputable def p1_derivX {k : Type*} [CommRing k]
    (G : Polynomial (Polynomial k)) : Polynomial (Polynomial k) :=
  G.sum (fun j c => Polynomial.monomial j (Polynomial.derivative c))

private lemma p1_coeff_derivX {k : Type*} [CommRing k]
    (G : Polynomial (Polynomial k)) (m : ℕ) :
    (p1_derivX G).coeff m = Polynomial.derivative (G.coeff m) := by
  classical
  dsimp only [p1_derivX, Polynomial.sum]
  rw [p1_sum_coeff]
  by_cases hm : m ∈ G.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [Polynomial.coeff_monomial, hjm]
    · intro hnot
      exact absurd hm hnot
  · have hGm0 : G.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
    rw [hGm0, map_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjm : j ≠ m := fun heq => hm (heq ▸ hj)
    simp [Polynomial.coeff_monomial, hjm]

private lemma p1_derivX_add {k : Type*} [CommRing k]
    (A B : Polynomial (Polynomial k)) :
    p1_derivX (A + B) = p1_derivX A + p1_derivX B := by
  ext j l
  simp [p1_coeff_derivX]

private lemma p1_derivX_C {k : Type*} [CommRing k] (p : Polynomial k) :
    p1_derivX (Polynomial.C p) = Polynomial.C (Polynomial.derivative p) := by
  ext j l
  by_cases hj : j = 0
  · subst hj; simp [p1_coeff_derivX]
  · simp [p1_coeff_derivX, Polynomial.coeff_C_of_ne_zero hj]

private lemma p1_derivX_X {k : Type*} [CommRing k] :
    p1_derivX (Polynomial.X : Polynomial (Polynomial k)) = 0 := by
  ext j l
  by_cases hj : j = 1
  · subst hj; simp [p1_coeff_derivX]
  · have hne : (1 : ℕ) ≠ j := fun h => hj h.symm
    simp [p1_coeff_derivX, Polynomial.coeff_X, hne]

private lemma p1_derivX_mul {k : Type*} [CommRing k]
    (A B : Polynomial (Polynomial k)) :
    p1_derivX (A * B) = p1_derivX A * B + A * p1_derivX B := by
  have hsum_deriv : ∀ (m : ℕ) (g : ℕ → Polynomial k),
      Polynomial.derivative (∑ i ∈ Finset.range m, g i) =
        ∑ i ∈ Finset.range m, Polynomial.derivative (g i) := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Polynomial.derivative_add, ih, Finset.sum_range_succ]
  ext1
  ext1 n
  change (p1_derivX (A * B)).coeff n = (p1_derivX A * B + A * p1_derivX B).coeff n
  rw [p1_coeff_derivX, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    hsum_deriv, ← Finset.sum_add_distrib]
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.derivative_mul, p1_coeff_derivX, p1_coeff_derivX]

private lemma p1_totalDeg_derivX_le {k : Type*} [CommRing k]
    (G : Polynomial (Polynomial k)) :
    totalDeg (p1_derivX G) ≤ totalDeg G := by
  rw [p1_totalDeg_le_iff]
  intro j hj
  rw [p1_coeff_derivX] at hj ⊢
  have hGj_ne : G.coeff j ≠ 0 := fun h0 => hj (by simp [h0])
  have h1 := (p1_totalDeg_le_iff G _).mp le_rfl j hGj_ne
  have h2 := Polynomial.natDegree_derivative_le (G.coeff j)
  omega

private lemma p1_totalDeg_derivX_le_sub_one {k : Type*} [CommRing k]
    {G : Polynomial (Polynomial k)} {d : ℕ} (hd : 1 ≤ d) (hTot : totalDeg G ≤ d) :
    totalDeg (p1_derivX G) ≤ d - 1 := by
  rw [p1_totalDeg_le_iff]
  intro j hj
  rw [p1_coeff_derivX] at hj ⊢
  have hGj_ne : G.coeff j ≠ 0 := fun h0 => hj (by simp [h0])
  have hdeg_pos : 1 ≤ (G.coeff j).natDegree := by
    by_contra! h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h0)
    rw [hC, Polynomial.derivative_C] at hj
    exact hj rfl
  have h1 := (p1_totalDeg_le_iff G d).mp hTot j hGj_ne
  have h2 := Polynomial.natDegree_derivative_le (G.coeff j)
  omega

private lemma p1_totalDeg_derivY_le {k : Type*} [CommRing k]
    (G : Polynomial (Polynomial k)) :
    totalDeg (Polynomial.derivative G) ≤ totalDeg G := by
  rw [p1_totalDeg_le_iff]
  intro j hj
  rw [Polynomial.coeff_derivative] at hj ⊢
  have hGsucc_ne : G.coeff (j + 1) ≠ 0 := left_ne_zero_of_mul hj
  have h1 := (p1_totalDeg_le_iff G _).mp le_rfl (j + 1) hGsucc_ne
  have hcast : ((j : Polynomial k) + 1) = Polynomial.C ((j + 1 : ℕ) : k) := by simp
  have h2 : (G.coeff (j + 1) * ((j : Polynomial k) + 1)).natDegree ≤
      (G.coeff (j + 1)).natDegree := by
    rw [hcast, mul_comm]
    exact Polynomial.natDegree_C_mul_le _ _
  omega

private noncomputable def p1_D0 {k : Type*} [CommRing k]
    (F G : Polynomial (Polynomial k)) : Polynomial (Polynomial k) :=
  Polynomial.derivative F * p1_derivX G - p1_derivX F * Polynomial.derivative G

private lemma p1_totalDeg_D0_le {q : ℕ} [Fact q.Prime]
    {F : Polynomial (Polynomial (ZMod q))} {d : ℕ}
    (hd : 1 ≤ d) (hdq : d < q)
    (hMonic : F.Monic) (hDegY : F.natDegree = d) (hTotF : totalDeg F ≤ d)
    (G : Polynomial (Polynomial (ZMod q))) (m : ℕ) (hTotG : totalDeg G ≤ m) :
    totalDeg (p1_D0 F G) ≤ m + d := by
  obtain ⟨_, _, hFy_tot, _⟩ := p1_derivY_props hd hdq hMonic hDegY hTotF
  have hFx_tot : totalDeg (p1_derivX F) ≤ d - 1 := p1_totalDeg_derivX_le_sub_one hd hTotF
  have hGx_tot : totalDeg (p1_derivX G) ≤ m := le_trans (p1_totalDeg_derivX_le G) hTotG
  have hGy_tot : totalDeg (Polynomial.derivative G) ≤ m := le_trans (p1_totalDeg_derivY_le G) hTotG
  dsimp only [p1_D0]
  refine le_trans (p1_totalDeg_sub_le _ _) (max_le ?_ ?_)
  · have hmul := p1_totalDeg_mul_le (Polynomial.derivative F) (p1_derivX G)
    omega
  · have hmul := p1_totalDeg_mul_le (p1_derivX F) (Polynomial.derivative G)
    omega

private noncomputable def p1_Q {k : Type*} [CommRing k]
    (F f : Polynomial (Polynomial k)) : ℕ → Polynomial (Polynomial k)
  | 0 => f
  | r + 1 =>
      Polynomial.derivative F * p1_D0 F (p1_Q F f r) -
        Polynomial.C (Polynomial.C (2 * (r : k))) * p1_Q F f r *
          p1_D0 F (Polynomial.derivative F)

private lemma p1_totalDeg_Q_le {q : ℕ} [Fact q.Prime]
    {F f : Polynomial (Polynomial (ZMod q))} {d a : ℕ}
    (hd : 1 ≤ d) (hdq : d < q)
    (hMonic : F.Monic) (hDegY : F.natDegree = d) (hTotF : totalDeg F ≤ d)
    (hTotf : totalDeg f ≤ a) (r : ℕ) :
    totalDeg (p1_Q F f r) ≤ a + 2 * d * r := by
  obtain ⟨_, _, hFy_tot, _⟩ := p1_derivY_props hd hdq hMonic hDegY hTotF
  have hD0Fy_tot : totalDeg (p1_D0 F (Polynomial.derivative F)) ≤ 2 * d := by
    have := p1_totalDeg_D0_le hd hdq hMonic hDegY hTotF (Polynomial.derivative F) (d - 1) hFy_tot
    omega
  induction r with
  | zero => simpa [p1_Q] using hTotf
  | succ r ih =>
    dsimp only [p1_Q]
    refine le_trans (p1_totalDeg_sub_le _ _) (max_le ?_ ?_)
    · have hD0Q := p1_totalDeg_D0_le hd hdq hMonic hDegY hTotF (p1_Q F f r) (a + 2 * d * r) ih
      have hmul := p1_totalDeg_mul_le (Polynomial.derivative F) (p1_D0 F (p1_Q F f r))
      have : a + 2 * d * (r + 1) = a + 2 * d * r + 2 * d := by ring
      omega
    · rw [mul_assoc]
      refine le_trans (p1_totalDeg_smul_le _ _) ?_
      have hmul := p1_totalDeg_mul_le (p1_Q F f r) (p1_D0 F (Polynomial.derivative F))
      have : a + 2 * d * (r + 1) = a + 2 * d * r + 2 * d := by ring
      omega

private lemma p1_deriv_shiftHom {k : Type*} [CommRing k]
    (x₀ : k) (p : Polynomial k) :
    PowerSeries.derivative (p1_shiftHom x₀ p) = p1_shiftHom x₀ (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => simp [p1_shiftHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n a ih =>
    have hP : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, ← mul_assoc]
    have hX : p1_shiftHom x₀ Polynomial.X = PowerSeries.C x₀ + PowerSeries.X := by
      simp [p1_shiftHom]
    have hdX : PowerSeries.derivative (p1_shiftHom x₀ Polynomial.X) = 1 := by
      rw [hX, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add]
    rw [hP]
    conv_lhs => rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hdX]
    conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add, map_mul]
    ring

private lemma p1_deriv_evalBranch {k : Type*} [CommRing k]
    (x₀ : k) (y : PowerSeries k) (G : Polynomial (Polynomial k)) :
    PowerSeries.derivative (p1_evalBranch x₀ y G) =
      p1_evalBranch x₀ y (p1_derivX G) +
        p1_evalBranch x₀ y (Polynomial.derivative G) * PowerSeries.derivative y := by
  let β := p1_evalBranch x₀ y
  change PowerSeries.derivative (β G) =
    β (p1_derivX G) + β (Polynomial.derivative G) * PowerSeries.derivative y
  induction G using Polynomial.induction_on with
  | C p =>
    have hβC : ∀ q : Polynomial k, β (Polynomial.C q) = p1_shiftHom x₀ q := by
      intro q; simp [β, p1_evalBranch]
    rw [hβC, p1_derivX_C, hβC, Polynomial.derivative_C, map_zero, zero_mul, add_zero,
      p1_deriv_shiftHom]
  | add A B ihA ihB =>
    rw [map_add, map_add, ihA, ihB, p1_derivX_add, Polynomial.derivative_add, map_add, map_add]
    ring
  | monomial n p ih =>
    have hP : Polynomial.C p * Polynomial.X ^ (n + 1) =
        (Polynomial.C p * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, ← mul_assoc]
    have hβX : β Polynomial.X = y := by simp [β, p1_evalBranch]
    rw [hP]
    conv_lhs => rw [map_mul, hβX, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    conv_rhs =>
      rw [p1_derivX_mul, p1_derivX_X, mul_zero, add_zero,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
        map_mul, map_add, map_mul, hβX]
    ring

private lemma p1_evalBranch_D0 {k : Type*} [CommRing k]
    {x₀ : k} {y : PowerSeries k} {F : Polynomial (Polynomial k)}
    (hroot : p1_evalBranch x₀ y F = 0)
    (G : Polynomial (Polynomial k)) :
    p1_evalBranch x₀ y (p1_D0 F G) =
      p1_evalBranch x₀ y (Polynomial.derivative F) *
        PowerSeries.derivative (p1_evalBranch x₀ y G) := by
  let β := p1_evalBranch x₀ y
  have hF_chain := p1_deriv_evalBranch x₀ y F
  rw [hroot, map_zero] at hF_chain
  have hG_chain := p1_deriv_evalBranch x₀ y G
  change β (Polynomial.derivative F * p1_derivX G - p1_derivX F * Polynomial.derivative G) =
    β (Polynomial.derivative F) * PowerSeries.derivative (β G)
  rw [map_sub, map_mul, map_mul, hG_chain]
  change 0 = β (p1_derivX F) + β (Polynomial.derivative F) * PowerSeries.derivative y at hF_chain
  have hFx : β (p1_derivX F) = -(β (Polynomial.derivative F) * PowerSeries.derivative y) := by
    linear_combination -hF_chain
  rw [hFx]
  ring

private lemma p1_evalBranch_Q {k : Type*} [CommRing k]
    {x₀ : k} {y : PowerSeries k} {F : Polynomial (Polynomial k)}
    (hroot : p1_evalBranch x₀ y F = 0)
    (f : Polynomial (Polynomial k)) (r : ℕ) :
    p1_evalBranch x₀ y (p1_Q F f r) =
      (p1_evalBranch x₀ y (Polynomial.derivative F)) ^ (2 * r) *
        ((PowerSeries.derivative : PowerSeries k → PowerSeries k)^[r]
          (p1_evalBranch x₀ y f)) := by
  let β := p1_evalBranch x₀ y
  let u := β (Polynomial.derivative F)
  induction r with
  | zero => simp [p1_Q]
  | succ r ih =>
    change β (Polynomial.derivative F * p1_D0 F (p1_Q F f r) -
      Polynomial.C (Polynomial.C (2 * (r : k))) * p1_Q F f r *
        p1_D0 F (Polynomial.derivative F)) =
      u ^ (2 * (r + 1)) *
        ((PowerSeries.derivative : PowerSeries k → PowerSeries k)^[r + 1] (β f))
    rw [map_sub, map_mul, map_mul, map_mul,
      p1_evalBranch_D0 hroot (p1_Q F f r),
      p1_evalBranch_D0 hroot (Polynomial.derivative F)]
    change u * (u * PowerSeries.derivative (β (p1_Q F f r))) -
      β (Polynomial.C (Polynomial.C (2 * (r : k)))) * β (p1_Q F f r) *
        (u * PowerSeries.derivative u) = _
    have hβC : β (Polynomial.C (Polynomial.C (2 * (r : k)))) =
        2 * (r : PowerSeries k) := by
      have : β (Polynomial.C (Polynomial.C (2 * (r : k)))) = PowerSeries.C (2 * (r : k)) := by
        simp [β, p1_evalBranch, p1_shiftHom]
      rw [this, map_mul, map_ofNat, map_natCast]
    rw [hβC, ih, Function.iterate_succ_apply']
    let gr := (PowerSeries.derivative : PowerSeries k → PowerSeries k)^[r] (β f)
    change u * (u * PowerSeries.derivative (u ^ (2 * r) * gr)) -
      (2 * (r : PowerSeries k)) * (u ^ (2 * r) * gr) * (u * PowerSeries.derivative u) =
      u ^ (2 * (r + 1)) * PowerSeries.derivative gr
    cases r with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Nat.zero_add, Nat.mul_one]
      ring
    | succ m =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        PowerSeries.derivative_pow u (2 * (m + 1))]
      have hpow_sub : u * u ^ (2 * (m + 1) - 1) = u ^ (2 * (m + 1)) := by
        have h1 : 1 + (2 * (m + 1) - 1) = 2 * (m + 1) := by omega
        calc
          u * u ^ (2 * (m + 1) - 1) = u ^ 1 * u ^ (2 * (m + 1) - 1) := by rw [pow_one]
          _ = u ^ (1 + (2 * (m + 1) - 1)) := (pow_add u 1 _).symm
          _ = u ^ (2 * (m + 1)) := by rw [h1]
      have hpow_next : u ^ (2 * (m + 1 + 1)) = u * u * u ^ (2 * (m + 1)) := by
        have h2 : 2 * (m + 1 + 1) = 1 + 1 + 2 * (m + 1) := by omega
        rw [h2, pow_add, pow_add, pow_one]
      have hcast2 : ((2 * (m + 1) : ℕ) : PowerSeries k) =
          2 * ((m + 1 : ℕ) : PowerSeries k) := by push_cast; ring
      rw [hpow_next, hcast2]
      calc
        u * (u * (u ^ (2 * (m + 1)) * PowerSeries.derivative gr +
            gr * (2 * ((m + 1 : ℕ) : PowerSeries k) * u ^ (2 * (m + 1) - 1) *
              PowerSeries.derivative u))) -
          2 * ((m + 1 : ℕ) : PowerSeries k) * (u ^ (2 * (m + 1)) * gr) *
            (u * PowerSeries.derivative u)
          = u * u * u ^ (2 * (m + 1)) * PowerSeries.derivative gr +
              2 * ((m + 1 : ℕ) : PowerSeries k) * gr * (u * u ^ (2 * (m + 1) - 1)) *
                (u * PowerSeries.derivative u) -
              2 * ((m + 1 : ℕ) : PowerSeries k) * (u ^ (2 * (m + 1)) * gr) *
                (u * PowerSeries.derivative u) := by ring
        _ = u * u * u ^ (2 * (m + 1)) * PowerSeries.derivative gr := by
              rw [hpow_sub]; ring

private lemma p1_iterate_deriv_mul_pow_char {q : ℕ} [Fact q.Prime]
    (A B : PowerSeries (ZMod q)) (r : ℕ) :
    ((PowerSeries.derivative : PowerSeries (ZMod q) → PowerSeries (ZMod q))^[r]
      (A * B ^ q)) =
      ((PowerSeries.derivative : PowerSeries (ZMod q) → PowerSeries (ZMod q))^[r] A) *
        B ^ q := by
  have hchar : CharP (PowerSeries (ZMod q)) q :=
    ⟨fun n => by
      rw [← map_natCast PowerSeries.C, ← ZMod.natCast_eq_zero_iff]
      exact ⟨fun h => by simpa using congrArg PowerSeries.constantCoeff h,
        fun h => by simp [h]⟩⟩
  have hBq0 : PowerSeries.derivative (B ^ q) = 0 := by
    rw [PowerSeries.derivative_pow, CharP.cast_eq_zero (PowerSeries (ZMod q)) q,
      zero_mul, zero_mul]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hBq0, Function.iterate_succ_apply']
    ring

private lemma p1_exists_kernel_vec {k α γ : Type*} [Field k] [Fintype α] [Fintype γ]
    (L : (α → k) →ₗ[k] (γ → k))
    (hcard : Fintype.card γ < Fintype.card α) :
    ∃ c : α → k, c ≠ 0 ∧ L c = 0 := by
  by_contra! hall
  have hinj : Function.Injective L := by
    intro x y hxy
    have h0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    by_contra hne
    exact hall (x - y) (sub_ne_zero.mpr hne) h0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
  omega

private lemma p1_param_bounds {d q : ℕ} (hd : 1 ≤ d) (hq : (404 * d ^ 3) ^ 2 ≤ q) :
    let s := Nat.sqrt q
    let J := s / (4 * d)
    let a := J ^ 2
    let b := J / d + 10 * d + 11
    101 * d ^ 2 ≤ J ∧
      101 ≤ J ∧
      (4 * d * J) * (4 * d * J) ≤ q ∧
      q ≤ (8 * d * J) * (8 * d * J) ∧
      d < q ∧
      J < q ∧
      d * a < q ∧
      J + 10 * d ^ 2 + 10 * d + 1 ≤ d * b ∧
      d * b ≤ J + 10 * d ^ 2 + 11 * d ∧
      d - 1 ≤ a ∧
      d - 1 ≤ b := by
  dsimp only
  set s := Nat.sqrt q
  have hs_lo : 404 * d ^ 3 ≤ s := Nat.le_sqrt.mpr (by simpa [sq] using hq)
  have hs_sq : s * s ≤ q := Nat.sqrt_le q
  have hq_lt_succ : q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt q
  set J := s / (4 * d)
  have h4dJ_le_s : 4 * d * J ≤ s := Nat.mul_div_le s (4 * d)
  have hs_lt_4dJ1 : s < 4 * d * (J + 1) := by
    have hdiv := Nat.div_add_mod s (4 * d)
    have hmod := Nat.mod_lt s (show 0 < 4 * d by omega)
    dsimp only [J]
    linarith [show 4 * d * (s / (4 * d) + 1) = 4 * d * (s / (4 * d)) + 4 * d by ring]
  have hd2_ge_one : 1 ≤ d ^ 2 := by
    have : 1 * 1 ≤ d * d := Nat.mul_le_mul hd hd
    simpa [sq] using this
  have hd_le_d3 : d ≤ d ^ 3 := by
    have : d * 1 ≤ d * d ^ 2 := Nat.mul_le_mul_left d hd2_ge_one
    linarith [show d * d ^ 2 = d ^ 3 by ring]
  have hJ_lo : 101 * d ^ 2 ≤ J := by
    have h1 : 4 * d * (101 * d ^ 2) < 4 * d * (J + 1) := by
      calc
        4 * d * (101 * d ^ 2) = 404 * d ^ 3 := by ring
        _ ≤ s := hs_lo
        _ < 4 * d * (J + 1) := hs_lt_4dJ1
    have h2 : 101 * d ^ 2 < J + 1 := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hJ_ge_101 : 101 ≤ J := by
    have : 101 * 1 ≤ 101 * d ^ 2 := Nat.mul_le_mul_left 101 hd2_ge_one
    omega
  have h16_le_q : (4 * d * J) * (4 * d * J) ≤ q :=
    le_trans (Nat.mul_le_mul h4dJ_le_s h4dJ_le_s) hs_sq
  have hq_le_8dJ : q ≤ (8 * d * J) * (8 * d * J) := by
    have h1 : s + 1 ≤ 4 * d * (J + 1) := hs_lt_4dJ1
    have h2 : 4 * d * (J + 1) ≤ 8 * d * J := by
      have : 4 * d * 1 ≤ 4 * d * J := Nat.mul_le_mul_left (4 * d) (by omega)
      linarith
    have h3 : s + 1 ≤ 8 * d * J := le_trans h1 h2
    exact le_trans (le_of_lt hq_lt_succ) (Nat.mul_le_mul h3 h3)
  have hdJ_pos : 1 ≤ d * J := Nat.mul_le_mul hd (show 1 ≤ J by omega)
  have hdq : d < q := by
    have h1 : d < (4 * d * J) * (4 * d * J) := by
      calc
        d ≤ d * J := Nat.le_mul_of_pos_right d (by omega)
        _ < 16 * (d * J) * (d * J) := by nlinarith
        _ = (4 * d * J) * (4 * d * J) := by ring
    omega
  have hJq : J < q := by
    have h1 : J < (4 * d * J) * (4 * d * J) := by
      calc
        J ≤ d * J := Nat.le_mul_of_pos_left J hd
        _ < 16 * (d * J) * (d * J) := by nlinarith
        _ = (4 * d * J) * (4 * d * J) := by ring
    omega
  have hdaq : d * J ^ 2 < q := by
    have h1 : d * J ^ 2 < (4 * d * J) * (4 * d * J) := by
      have hd2J2 : d * J ^ 2 ≤ d ^ 2 * J ^ 2 := by
        have : d * 1 ≤ d * d := Nat.mul_le_mul_left d hd
        nlinarith
      have hpos : 1 ≤ d ^ 2 * J ^ 2 := by nlinarith
      linarith [show (4 * d * J) * (4 * d * J) = 16 * (d ^ 2 * J ^ 2) by ring]
    omega
  set b := J / d + 10 * d + 11
  have hd_mul_div_le : d * (J / d) ≤ J := Nat.mul_div_le J d
  have hJ_lt_d_div : J < d * (J / d) + d := by
    have hdiv := Nat.div_add_mod J d
    have hmod := Nat.mod_lt J (show 0 < d by omega)
    linarith
  have hdb_eq : d * b = d * (J / d) + 10 * d ^ 2 + 11 * d := by
    dsimp only [b]; ring
  have hdb_lo : J + 10 * d ^ 2 + 10 * d + 1 ≤ d * b := by omega
  have hdb_hi : d * b ≤ J + 10 * d ^ 2 + 11 * d := by omega
  have ha_ge : d - 1 ≤ J ^ 2 := by
    have : d ≤ 101 * d ^ 2 := by nlinarith
    have : J ≤ J ^ 2 := by nlinarith
    omega
  have hb_ge : d - 1 ≤ b :=
    calc
      d - 1 ≤ 10 * d + 11 := by omega
      _ ≤ J / d + (10 * d + 11) := Nat.le_add_left _ _
      _ = b := by dsimp only [b]; ring
  exact ⟨hJ_lo, hJ_ge_101, h16_le_q, hq_le_8dJ, hdq, hJq, hdaq, hdb_lo, hdb_hi, ha_ge, hb_ge⟩

private lemma p1_card_cod_lt_dom {d J a b : ℕ}
    (hd : 1 ≤ d) (ha_eq : a = J ^ 2)
    (ha_ge : d - 1 ≤ a) (hb_ge : d - 1 ≤ b)
    (hJ_lo : 101 * d ^ 2 ≤ J)
    (hdb_lo : J + 10 * d ^ 2 + 10 * d + 1 ≤ d * b)
    (hdb_hi : d * b ≤ J + 10 * d ^ 2 + 11 * d) :
    Fintype.card (Σ r : Fin J, p1_Idx d (a + b + 2 * d * r.1)) <
      Fintype.card (Fin (p1_Idx d a).card × p1_Idx d b) := by
  let Na := (p1_Idx d a).card
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_sigma]
  simp_rw [Fintype.card_coe]
  suffices 4 * ((∑ r : Fin J, (p1_Idx d (a + b + 2 * d * r.1)).card : ℕ) : ℤ) <
      4 * ((Na * (p1_Idx d b).card : ℕ) : ℤ) by
    dsimp only [Na] at this
    omega
  have h2Na : 2 * (Na : ℤ) = 2 * (d : ℤ) * (a : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2 :=
    p1_two_mul_card_Idx hd ha_ge
  have h2Nb : 2 * ((p1_Idx d b).card : ℤ) =
      2 * (d : ℤ) * (b : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2 :=
    p1_two_mul_card_Idx hd hb_ge
  have h4Dom : 4 * ((Na * (p1_Idx d b).card : ℕ) : ℤ) =
      (2 * (Na : ℤ)) * (2 * ((p1_Idx d b).card : ℤ)) := by
    push_cast; ring
  have h2Cod_term : ∀ r : Fin J,
      2 * ((p1_Idx d (a + b + 2 * d * r.1)).card : ℤ) ≤
        2 * (d : ℤ) * (a : ℤ) + 2 * (d : ℤ) * (b : ℤ) +
          4 * (d : ℤ) ^ 2 * (J : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2 := by
    intro r
    have habr_ge : d - 1 ≤ a + b + 2 * d * r.1 := by omega
    have h2r := p1_two_mul_card_Idx hd habr_ge
    have hr_le : (r.1 : ℤ) ≤ (J : ℤ) := by exact_mod_cast (le_of_lt r.2)
    have hd2_nn : (0 : ℤ) ≤ (d : ℤ) ^ 2 := sq_nonneg (d : ℤ)
    have hmul : 4 * (d : ℤ) ^ 2 * (r.1 : ℤ) ≤ 4 * (d : ℤ) ^ 2 * (J : ℤ) :=
      mul_le_mul_of_nonneg_left hr_le (by positivity)
    push_cast at h2r
    linarith
  have h4Cod : 4 * ((∑ r : Fin J, (p1_Idx d (a + b + 2 * d * r.1)).card : ℕ) : ℤ) ≤
      2 * (J : ℤ) * (2 * (d : ℤ) * (a : ℤ) + 2 * (d : ℤ) * (b : ℤ) +
        4 * (d : ℤ) ^ 2 * (J : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2) := by
    rw [Nat.cast_sum]
    have hsum2 : 2 * (∑ r : Fin J, ((p1_Idx d (a + b + 2 * d * r.1)).card : ℤ)) ≤
        ∑ _r : Fin J, (2 * (d : ℤ) * (a : ℤ) + 2 * (d : ℤ) * (b : ℤ) +
          4 * (d : ℤ) ^ 2 * (J : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun r _ => h2Cod_term r)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum2
    linarith
  have ha_z : (a : ℤ) = (J : ℤ) ^ 2 := by rw [ha_eq]; push_cast; ring
  have hB_lo_z : (J : ℤ) + 10 * (d : ℤ) ^ 2 + 10 * (d : ℤ) + 1 ≤ (d : ℤ) * (b : ℤ) := by
    exact_mod_cast hdb_lo
  have hB_hi_z : (d : ℤ) * (b : ℤ) ≤ (J : ℤ) + 10 * (d : ℤ) ^ 2 + 11 * (d : ℤ) := by
    exact_mod_cast hdb_hi
  have hd_z : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hJ_z : 101 * (d : ℤ) ^ 2 ≤ (J : ℤ) := by exact_mod_cast hJ_lo
  have hd2_ge_1 : (1 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
  have hd3_z : (d : ℤ) ^ 2 ≤ (d : ℤ) ^ 3 := by
    have : (d : ℤ) ^ 2 * 1 ≤ (d : ℤ) ^ 2 * (d : ℤ) :=
      mul_le_mul_of_nonneg_left hd_z (sq_nonneg _)
    linarith
  have hNa_lo : 2 * (d : ℤ) * (J : ℤ) ^ 2 - (d : ℤ) ^ 2 ≤ 2 * (Na : ℤ) := by
    rw [h2Na, ha_z]; linarith
  have hNb_lo : 2 * (J : ℤ) + 19 * (d : ℤ) ^ 2 ≤ 2 * ((p1_Idx d b).card : ℤ) := by
    rw [h2Nb]; linarith
  have hNa_lo_nn : 0 ≤ 2 * (d : ℤ) * (J : ℤ) ^ 2 - (d : ℤ) ^ 2 := by
    have hJ2_ge : (d : ℤ) ^ 2 ≤ (J : ℤ) ^ 2 := by nlinarith
    have : (d : ℤ) ^ 2 * 1 ≤ (d : ℤ) * (J : ℤ) ^ 2 := by nlinarith
    linarith
  have hNb_nn : 0 ≤ 2 * ((p1_Idx d b).card : ℤ) := by positivity
  have hprod_lo : (2 * (d : ℤ) * (J : ℤ) ^ 2 - (d : ℤ) ^ 2) *
      (2 * (J : ℤ) + 19 * (d : ℤ) ^ 2) ≤
      4 * ((Na * (p1_Idx d b).card : ℕ) : ℤ) := by
    rw [h4Dom]
    exact mul_le_mul hNa_lo hNb_lo (by linarith) (by positivity)
  have hJ_nn : (0 : ℤ) ≤ (J : ℤ) := by linarith
  have hCod_hi : 4 * ((∑ r : Fin J, (p1_Idx d (a + b + 2 * d * r.1)).card : ℕ) : ℤ) ≤
      2 * (J : ℤ) * (2 * (d : ℤ) * (J : ℤ) ^ 2 +
        2 * ((J : ℤ) + 10 * (d : ℤ) ^ 2 + 11 * (d : ℤ)) +
        4 * (d : ℤ) ^ 2 * (J : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2) := by
    rw [ha_z] at h4Cod
    have hmulJ := mul_le_mul_of_nonneg_left (show
      2 * (d : ℤ) * (J : ℤ) ^ 2 + 2 * ((d : ℤ) * (b : ℤ)) +
        4 * (d : ℤ) ^ 2 * (J : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2 ≤
      2 * (d : ℤ) * (J : ℤ) ^ 2 +
        2 * ((J : ℤ) + 10 * (d : ℤ) ^ 2 + 11 * (d : ℤ)) +
        4 * (d : ℤ) ^ 2 * (J : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2 by linarith)
      (mul_nonneg (by norm_num : (0 : ℤ) ≤ 2) hJ_nn)
    linarith
  have hd3J2 : (d : ℤ) ^ 2 * (J : ℤ) ^ 2 ≤ (d : ℤ) ^ 3 * (J : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right hd3_z (sq_nonneg _)
  have hJ2_le_d3J2 : (J : ℤ) ^ 2 ≤ (d : ℤ) ^ 3 * (J : ℤ) ^ 2 := by
    have : 1 * (J : ℤ) ^ 2 ≤ (d : ℤ) ^ 2 * (J : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right hd2_ge_1 (sq_nonneg _)
    linarith
  have hdJ_le_J2 : (40 * (d : ℤ) ^ 2 + 50 * (d : ℤ)) * (J : ℤ) ≤ (J : ℤ) ^ 2 := by
    have h90 : 40 * (d : ℤ) ^ 2 + 50 * (d : ℤ) ≤ (J : ℤ) := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h90 hJ_nn) (by ring_nf; exact le_rfl)
  have hd4_le_J2 : 19 * (d : ℤ) ^ 4 < (J : ℤ) ^ 2 := by nlinarith
  linarith [show (2 * (d : ℤ) * (J : ℤ) ^ 2 - (d : ℤ) ^ 2) * (2 * (J : ℤ) + 19 * (d : ℤ) ^ 2) -
    2 * (J : ℤ) * (2 * (d : ℤ) * (J : ℤ) ^ 2 +
      2 * ((J : ℤ) + 10 * (d : ℤ) ^ 2 + 11 * (d : ℤ)) +
      4 * (d : ℤ) ^ 2 * (J : ℤ) + 3 * (d : ℤ) - (d : ℤ) ^ 2) =
    38 * ((d : ℤ) ^ 3 * (J : ℤ) ^ 2) - 4 * (J : ℤ) ^ 2 - 8 * ((d : ℤ) ^ 2 * (J : ℤ) ^ 2) -
      (40 * (d : ℤ) ^ 2 + 50 * (d : ℤ)) * (J : ℤ) - 19 * (d : ℤ) ^ 4 by ring]

private lemma p1_final_real_bound {d q J b nSimple nSing : ℕ}
    (_hd : 1 ≤ d) (hJ_pos : 1 ≤ J) (hq_pos : 1 ≤ q)
    (h16_le_q : (4 * d * J) * (4 * d * J) ≤ q)
    (hq_le_8dJ : q ≤ (8 * d * J) * (8 * d * J))
    (hdb_hi : d * b ≤ J + 10 * d ^ 2 + 11 * d)
    (hSimple_mul_J : nSimple * J ≤ d * (J ^ 2 + q * b))
    (hSing_card : nSing ≤ d ^ 2 * (d - 1)) :
    (((nSimple + nSing : ℕ) : ℝ)) ≤
      (q : ℝ) + ((8 * d ^ 2 * (10 * d + 11) + d ^ 3 + 1 : ℕ) : ℝ) * Real.sqrt (q : ℝ) := by
  let S_real : ℝ := Real.sqrt (q : ℝ)
  have hS_nn : 0 ≤ S_real := Real.sqrt_nonneg (q : ℝ)
  have hS_sq : S_real * S_real = (q : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg q)
  have hS_ge_one : (1 : ℝ) ≤ S_real := by
    have hq1 : (1 : ℝ) * 1 ≤ S_real * S_real := by
      rw [hS_sq]; exact_mod_cast hq_pos
    nlinarith
  have hSing_real : (nSing : ℝ) ≤ ((d ^ 3 : ℕ) : ℝ) * S_real := by
    have h1 : nSing ≤ d ^ 3 := by
      calc
        nSing ≤ d ^ 2 * (d - 1) := hSing_card
        _ ≤ d ^ 2 * d := Nat.mul_le_mul_left _ (Nat.sub_le d 1)
        _ = d ^ 3 := by ring
    have h1r : (nSing : ℝ) ≤ ((d ^ 3 : ℕ) : ℝ) := by exact_mod_cast h1
    have hd3_le : ((d ^ 3 : ℕ) : ℝ) * 1 ≤ ((d ^ 3 : ℕ) : ℝ) * S_real :=
      mul_le_mul_of_nonneg_left hS_ge_one (Nat.cast_nonneg _)
    linarith
  have h4dJ_le_S : ((4 * d * J : ℕ) : ℝ) ≤ S_real := by
    have hsq : ((4 * d * J : ℕ) : ℝ) * ((4 * d * J : ℕ) : ℝ) ≤ S_real * S_real := by
      rw [hS_sq]; exact_mod_cast h16_le_q
    have hnn : (0 : ℝ) ≤ ((4 * d * J : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hS_le_8dJ : S_real ≤ ((8 * d * J : ℕ) : ℝ) := by
    have hsq : S_real * S_real ≤ ((8 * d * J : ℕ) : ℝ) * ((8 * d * J : ℕ) : ℝ) := by
      rw [hS_sq]; exact_mod_cast hq_le_8dJ
    have hnn : (0 : ℝ) ≤ ((8 * d * J : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdJ_le_S : ((d * J : ℕ) : ℝ) ≤ S_real := by
    have h1 : d * J ≤ 4 * d * J := by
      calc
        d * J = 1 * (d * J) := (one_mul _).symm
        _ ≤ 4 * (d * J) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * d * J := by ring
    have h1r : ((d * J : ℕ) : ℝ) ≤ ((4 * d * J : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hSimple_real : (nSimple : ℝ) ≤
      (q : ℝ) + ((8 * d ^ 2 * (10 * d + 11) + 1 : ℕ) : ℝ) * S_real := by
    have hJ_pos_r : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ_pos
    refine le_of_mul_le_mul_right ?_ hJ_pos_r
    have hnat_hi : nSimple * J ≤ q * J + (d * J) * J + q * (d * (10 * d + 11)) := by
      have h2 : d * b ≤ J + d * (10 * d + 11) := by
        calc
          d * b ≤ J + 10 * d ^ 2 + 11 * d := hdb_hi
          _ = J + d * (10 * d + 11) := by ring
      have h3 : q * (d * b) ≤ q * (J + d * (10 * d + 11)) := Nat.mul_le_mul_left q h2
      calc
        nSimple * J ≤ d * (J ^ 2 + q * b) := hSimple_mul_J
        _ = d * J ^ 2 + q * (d * b) := by ring
        _ ≤ d * J ^ 2 + q * (J + d * (10 * d + 11)) := Nat.add_le_add_left h3 _
        _ = q * J + (d * J) * J + q * (d * (10 * d + 11)) := by ring
    have hreal_hi : (nSimple : ℝ) * (J : ℝ) ≤
        (q : ℝ) * (J : ℝ) + ((d * J : ℕ) : ℝ) * (J : ℝ) +
          (q : ℝ) * ((d * (10 * d + 11) : ℕ) : ℝ) := by
      exact_mod_cast hnat_hi
    have hterm2 : ((d * J : ℕ) : ℝ) * (J : ℝ) ≤ S_real * (J : ℝ) :=
      mul_le_mul_of_nonneg_right hdJ_le_S (Nat.cast_nonneg J)
    have hterm3 : (q : ℝ) * ((d * (10 * d + 11) : ℕ) : ℝ) ≤
        ((8 * d ^ 2 * (10 * d + 11) : ℕ) : ℝ) * S_real * (J : ℝ) := by
      rw [← hS_sq]
      have hc_nn : (0 : ℝ) ≤ ((d * (10 * d + 11) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hSS : S_real * S_real ≤ S_real * ((8 * d * J : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hS_le_8dJ hS_nn
      have hmulc : (S_real * S_real) * ((d * (10 * d + 11) : ℕ) : ℝ) ≤
          (S_real * ((8 * d * J : ℕ) : ℝ)) * ((d * (10 * d + 11) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hSS hc_nn
      have heq : (S_real * ((8 * d * J : ℕ) : ℝ)) * ((d * (10 * d + 11) : ℕ) : ℝ) =
          ((8 * d ^ 2 * (10 * d + 11) : ℕ) : ℝ) * S_real * (J : ℝ) := by
        push_cast; ring
      linarith
    have hcast_coeff : ((8 * d ^ 2 * (10 * d + 11) + 1 : ℕ) : ℝ) =
        ((8 * d ^ 2 * (10 * d + 11) : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast_coeff]
    linarith
  have hK_eq : ((8 * d ^ 2 * (10 * d + 11) + d ^ 3 + 1 : ℕ) : ℝ) =
      ((8 * d ^ 2 * (10 * d + 11) + 1 : ℕ) : ℝ) + ((d ^ 3 : ℕ) : ℝ) := by
    push_cast; ring
  change (((nSimple + nSing : ℕ) : ℝ)) ≤
    (q : ℝ) + ((8 * d ^ 2 * (10 * d + 11) + d ^ 3 + 1 : ℕ) : ℝ) * S_real
  rw [Nat.cast_add, hK_eq]
  linarith

theorem stepanov_upper_bound
    (d : ℕ) (hd : 1 ≤ d)
    (q : ℕ) [Fact q.Prime]
    (hq : (404 * d ^ 3) ^ 2 ≤ q)
    (F : Polynomial (Polynomial (ZMod q)))
    (hMonic : F.Monic) (hDegY : F.natDegree = d) (hTot : totalDeg F ≤ d)
    (hAbsIrred : Irreducible (liftBiv F)) :
    (((Finset.univ : Finset (ZMod q × ZMod q)).filter
        (fun p => evalBiv F p.1 p.2 = 0)).card : ℝ) ≤
      (q : ℝ) + ((8 * d ^ 2 * (10 * d + 11) + d ^ 3 + 1 : ℕ) : ℝ) * Real.sqrt (q : ℝ) := by
  classical
  let s : ℕ := Nat.sqrt q
  let J : ℕ := s / (4 * d)
  let a : ℕ := J ^ 2
  let b : ℕ := J / d + 10 * d + 11
  have hbounds :
      101 * d ^ 2 ≤ J ∧
        101 ≤ J ∧
        (4 * d * J) * (4 * d * J) ≤ q ∧
        q ≤ (8 * d * J) * (8 * d * J) ∧
        d < q ∧
        J < q ∧
        d * a < q ∧
        J + 10 * d ^ 2 + 10 * d + 1 ≤ d * b ∧
        d * b ≤ J + 10 * d ^ 2 + 11 * d ∧
        d - 1 ≤ a ∧
        d - 1 ≤ b := p1_param_bounds hd hq
  rcases hbounds with
    ⟨hJ_lo, hJ_ge_101, h16_le_q, hq_le_8dJ, hdq, hJq, hdaq, hdb_lo, hdb_hi, ha_ge, hb_ge⟩
  let Fy := Polynomial.derivative F
  let Pts : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter (fun p => evalBiv F p.1 p.2 = 0)
  let SimplePts : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter (fun p => evalBiv F p.1 p.2 = 0 ∧ evalBiv Fy p.1 p.2 ≠ 0)
  let SingPts : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter (fun p => evalBiv F p.1 p.2 = 0 ∧ evalBiv Fy p.1 p.2 = 0)
  have hPts_union : Pts = SimplePts ∪ SingPts := by
    ext p
    simp only [Pts, SimplePts, SingPts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hPts_disj : Disjoint SimplePts SingPts := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact (Finset.mem_filter.mp hp₁).2.2 (Finset.mem_filter.mp hp₂).2.2
  have hPts_card : Pts.card = SimplePts.card + SingPts.card := by
    rw [hPts_union, Finset.card_union_of_disjoint hPts_disj]
  have hSing_card : SingPts.card ≤ d ^ 2 * (d - 1) :=
    p1_sing_pts_card_le hd hdq hMonic hDegY hTot hAbsIrred
  rw [show Pts.card = SimplePts.card + SingPts.card from hPts_card]
  by_cases hSimple_ne : SimplePts.Nonempty
  · obtain ⟨⟨x_star, y_star⟩, hstar_mem⟩ := hSimple_ne
    have hstar_prop := (Finset.mem_filter.mp hstar_mem).2
    obtain ⟨y_br, hbr_root, hbr_cc⟩ :=
      p1_lift_simple_root F hMonic x_star y_star hstar_prop.1 hstar_prop.2
    obtain ⟨f, hf_tot, hPsi_prop⟩ :=
      p1_exists_aux_family hd ha_ge hb_ge hdaq hMonic hDegY hTot hAbsIrred
        x_star y_star y_br hbr_root hbr_cc
    let Na := (p1_Idx d a).card
    let Dom := Fin Na × p1_Idx d b
    let Cod := Σ r : Fin J, p1_Idx d (a + b + 2 * d * r.1)
    let rem (i : Fin Na) (j : p1_Idx d b) (r : Fin J) :
        Polynomial (Polynomial (ZMod q)) :=
      Polynomial.modByMonic (p1_Q F (f i) r.1 * p1_mono (ZMod q) j.1) F
    let L : (Dom → ZMod q) →ₗ[ZMod q] (Cod → ZMod q) :=
      { toFun := fun c rw =>
          ∑ i : Fin Na, ∑ j : p1_Idx d b,
            c (i, j) * (((rem i j rw.1).coeff rw.2.1.1).coeff rw.2.1.2)
        map_add' := fun c₁ c₂ => by
          ext rw
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s₀ c => by
          ext rw
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum, mul_assoc] }
    have hcard_lt : Fintype.card Cod < Fintype.card Dom :=
      p1_card_cod_lt_dom hd rfl ha_ge hb_ge hJ_lo hdb_lo hdb_hi
    obtain ⟨c, hc_ne, hLc0⟩ := p1_exists_kernel_vec L hcard_lt
    let Psi : Polynomial (Polynomial (ZMod q)) :=
      ∑ i : Fin Na, ∑ j : p1_Idx d b,
        Polynomial.C (Polynomial.C (c (i, j))) * (f i * (p1_mono (ZMod q) j.1) ^ q)
    obtain ⟨hPsi_tot, hPsi_ndvd⟩ := hPsi_prop c hc_ne
    have hdvd_Sr : ∀ r : Fin J,
        F ∣ ∑ i : Fin Na, ∑ j : p1_Idx d b,
          Polynomial.C (Polynomial.C (c (i, j))) *
            (p1_Q F (f i) r.1 * p1_mono (ZMod q) j.1) := by
      intro r
      let rem_sum : Polynomial (Polynomial (ZMod q)) :=
        ∑ i : Fin Na, ∑ j : p1_Idx d b,
          Polynomial.C (Polynomial.C (c (i, j))) * rem i j r
      have hrem_tot : ∀ i : Fin Na, ∀ j : p1_Idx d b,
          totalDeg (rem i j r) ≤ a + b + 2 * d * r.1 := by
        intro i j
        have hQ_tot := p1_totalDeg_Q_le hd hdq hMonic hDegY hTot (hf_tot i) r.1
        have hg_tot := p1_totalDeg_mono_le (R := ZMod q) hb_ge j.2
        have hmul_tot : totalDeg (p1_Q F (f i) r.1 * p1_mono (ZMod q) j.1) ≤
            a + b + 2 * d * r.1 := by
          have := p1_totalDeg_mul_le (p1_Q F (f i) r.1) (p1_mono (ZMod q) j.1)
          omega
        exact p1_modByMonic_totalDeg_le hMonic hDegY hd hTot _ _ hmul_tot
      have hrem_sum_tot : totalDeg rem_sum ≤ a + b + 2 * d * r.1 := by
        refine p1_totalDeg_sum_le _ _ _ fun i _ => ?_
        refine p1_totalDeg_sum_le _ _ _ fun j _ => ?_
        exact le_trans (p1_totalDeg_smul_le _ _) (hrem_tot i j)
      have hrem_deg_lt : ∀ i : Fin Na, ∀ j : p1_Idx d b,
          (Polynomial.C (Polynomial.C (c (i, j))) * rem i j r).natDegree < d := by
        intro i j
        by_cases h0 : Polynomial.C (Polynomial.C (c (i, j))) * rem i j r = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        have hr0 : rem i j r ≠ 0 := right_ne_zero_of_mul h0
        have hlt : (rem i j r).degree < F.degree :=
          Polynomial.degree_modByMonic_lt _ hMonic
        rw [Polynomial.degree_eq_natDegree hr0,
          Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hMonic), hDegY] at hlt
        have hnat : (rem i j r).natDegree < d := by exact_mod_cast hlt
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hnat
      have hrem_sum_mod : Polynomial.modByMonic rem_sum F = rem_sum := by
        by_cases hrs0 : rem_sum = 0
        · simp [hrs0]
        have hdeg_le : rem_sum.natDegree ≤ d - 1 := by
          refine p1_natDegree_sum_le _ _ (d - 1) fun i _ => ?_
          refine p1_natDegree_sum_le _ _ (d - 1) fun j _ => ?_
          have := hrem_deg_lt i j
          omega
        have hlt : rem_sum.degree < F.degree := by
          rw [Polynomial.degree_eq_natDegree hrs0,
            Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hMonic), hDegY]
          exact Nat.cast_lt.mpr (by omega)
        exact (Polynomial.modByMonic_eq_self_iff hMonic).mpr hlt
      have habr_ge : d - 1 ≤ a + b + 2 * d * r.1 := by omega
      have hdvd_rem_sum : F ∣ rem_sum := by
        refine p1_modByMonic_eq_zero_of_Idx_coeffs hd habr_ge hMonic hDegY hTot
          hrem_sum_tot fun w => ?_
        rw [hrem_sum_mod]
        have hLw : L c ⟨r, w⟩ = 0 := congrFun hLc0 ⟨r, w⟩
        have hcoeff_eq : ((rem_sum.coeff w.1.1).coeff w.1.2) = L c ⟨r, w⟩ := by
          dsimp only [rem_sum, L, LinearMap.coe_mk, AddHom.coe_mk]
          rw [p1_sum_coeff, p1_sum_coeff]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [p1_sum_coeff, p1_sum_coeff]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        rw [hcoeff_eq, hLw]
      have hrem_sum_zero : rem_sum = 0 := by
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd hMonic, hrem_sum_mod] at hdvd_rem_sum
        exact hdvd_rem_sum
      have hdiff_dvd : F ∣ (∑ i : Fin Na, ∑ j : p1_Idx d b,
          Polynomial.C (Polynomial.C (c (i, j))) *
            (p1_Q F (f i) r.1 * p1_mono (ZMod q) j.1)) - rem_sum := by
        dsimp only [rem_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => ?_
        rw [← mul_sub]
        have hdiv : p1_Q F (f i) r.1 * p1_mono (ZMod q) j.1 - rem i j r =
            F * Polynomial.divByMonic (p1_Q F (f i) r.1 * p1_mono (ZMod q) j.1) F := by
          dsimp only [rem]
          have h := Polynomial.modByMonic_add_div (p1_Q F (f i) r.1 * p1_mono (ZMod q) j.1) F
          linear_combination -h
        rw [hdiv]
        exact ⟨Polynomial.C (Polynomial.C (c (i, j))) *
          Polynomial.divByMonic (p1_Q F (f i) r.1 * p1_mono (ZMod q) j.1) F, by ring⟩
      simpa [hrem_sum_zero] using hdiff_dvd
    have hbranch_vanish : ∀ (x₀ y₀ : ZMod q) (y : PowerSeries (ZMod q)),
        p1_evalBranch x₀ y F = 0 →
        PowerSeries.constantCoeff y = y₀ →
        evalBiv Fy x₀ y₀ ≠ 0 →
        J ≤ (p1_evalBranch x₀ y Psi).order.toNat := by
      intro x₀ y₀ y hy_root hy_cc hFy_ne
      let β₀ := p1_evalBranch x₀ y
      have hJ_ord : (J : ℕ∞) ≤ (β₀ Psi).order := by
        rw [PowerSeries.nat_le_order_iff]
        intro r hr
        let rFin : Fin J := ⟨r, hr⟩
        have hdvd_r := hdvd_Sr rFin
        have hβSr0 : β₀ (∑ i : Fin Na, ∑ j : p1_Idx d b,
            Polynomial.C (Polynomial.C (c (i, j))) *
              (p1_Q F (f i) r * p1_mono (ZMod q) j.1)) = 0 := by
          rcases hdvd_r with ⟨Q, hQ⟩
          change (∑ i : Fin Na, ∑ j : p1_Idx d b,
            Polynomial.C (Polynomial.C (c (i, j))) *
              (p1_Q F (f i) r * p1_mono (ZMod q) j.1)) = F * Q at hQ
          rw [hQ, map_mul, hy_root, zero_mul]
        let u := β₀ Fy
        have hu_cc : PowerSeries.constantCoeff u = evalBiv Fy x₀ y₀ :=
          p1_constantCoeff_evalBranch x₀ y₀ y hy_cc Fy
        have hu_pow_Dr : u ^ (2 * r) *
            ((PowerSeries.derivative : PowerSeries (ZMod q) → PowerSeries (ZMod q))^[r]
              (β₀ Psi)) =
            ∑ i : Fin Na, ∑ j : p1_Idx d b,
              PowerSeries.C (c (i, j)) * β₀ (p1_Q F (f i) r) *
                (β₀ (p1_mono (ZMod q) j.1)) ^ q := by
          dsimp only [Psi]
          rw [map_sum, PowerSeries.iterate_derivative_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, PowerSeries.iterate_derivative_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hβC : β₀ (Polynomial.C (Polynomial.C (c (i, j)))) =
              PowerSeries.C (c (i, j)) := by
            simp [β₀, p1_evalBranch, p1_shiftHom]
          rw [map_mul, map_mul, map_pow, hβC,
            ← PowerSeries.smul_eq_C_mul, PowerSeries.iterate_derivative_smul,
            PowerSeries.smul_eq_C_mul, p1_iterate_deriv_mul_pow_char,
            p1_evalBranch_Q hy_root (f i) r]
          ring
        have hcc_zero : PowerSeries.constantCoeff
            (u ^ (2 * r) *
              ((PowerSeries.derivative : PowerSeries (ZMod q) → PowerSeries (ZMod q))^[r]
                (β₀ Psi))) = 0 := by
          rw [hu_pow_Dr]
          have hcc_Sr : PowerSeries.constantCoeff
              (β₀ (∑ i : Fin Na, ∑ j : p1_Idx d b,
                Polynomial.C (Polynomial.C (c (i, j))) *
                  (p1_Q F (f i) r * p1_mono (ZMod q) j.1))) = 0 := by
            rw [hβSr0, map_zero]
          rw [← hcc_Sr]
          simp only [map_sum, map_mul, map_pow, PowerSeries.constantCoeff_C,
            ZMod.pow_card]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          have hβC : PowerSeries.constantCoeff
              (β₀ (Polynomial.C (Polynomial.C (c (i, j))))) = c (i, j) := by
            simp [β₀, p1_evalBranch, p1_shiftHom]
          rw [hβC]
          ring
        rw [map_mul, map_pow, hu_cc, PowerSeries.constantCoeff_iterate_derivative] at hcc_zero
        have hu_pow_ne : (evalBiv Fy x₀ y₀) ^ (2 * r) ≠ 0 := pow_ne_zero _ hFy_ne
        have hfac_coeff0 : (Nat.factorial r : ZMod q) * PowerSeries.coeff r (β₀ Psi) = 0 :=
          (mul_eq_zero.mp hcc_zero).resolve_left hu_pow_ne
        have hr_lt_q : r < q := lt_trans hr hJq
        have hfac_ne : (Nat.factorial r : ZMod q) ≠ 0 := by
          intro h0
          have hdvd_fac : q ∣ Nat.factorial r := (ZMod.natCast_eq_zero_iff _ q).mp h0
          have hle := ((Fact.out : q.Prime).dvd_factorial).mp hdvd_fac
          omega
        exact (mul_eq_zero.mp hfac_coeff0).resolve_left hfac_ne
      have hPsi_deg : Psi.natDegree ≤ a + q * b :=
        le_trans (p1_natDegree_le_totalDeg Psi) hPsi_tot
      have hR_ne : F.resultant Psi d (a + q * b) ≠ 0 :=
        p1_resultant_ne_zero hMonic hDegY hAbsIrred hPsi_deg hPsi_ndvd
      have hR_shift_ne : p1_shiftHom x₀ (F.resultant Psi d (a + q * b)) ≠ 0 :=
        p1_shiftHom_ne_zero x₀ hR_ne
      have hfib := p1_fiber_branch_orders_le hMonic hDegY hPsi_deg x₀ hR_shift_ne
        {y₀} (fun _ => y) (fun _ _ => hy_root)
        (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy_cc)
      have hβPsi_ne : β₀ Psi ≠ 0 := hfib.1 y₀ (Finset.mem_singleton_self y₀)
      rw [← PowerSeries.coe_toNat_order hβPsi_ne] at hJ_ord
      exact_mod_cast hJ_ord
    let m_Psi := a + q * b
    have hPsi_deg : Psi.natDegree ≤ m_Psi :=
      le_trans (p1_natDegree_le_totalDeg Psi) hPsi_tot
    let R_Psi := F.resultant Psi d m_Psi
    have hRPsi_ne : R_Psi ≠ 0 :=
      p1_resultant_ne_zero hMonic hDegY hAbsIrred hPsi_deg hPsi_ndvd
    have hRPsi_deg : R_Psi.natDegree ≤ d * m_Psi :=
      p1_resultant_natDegree_le F Psi d m_Psi hTot hPsi_tot
    let SimpleY (x₀ : ZMod q) : Finset (ZMod q) :=
      Finset.univ.filter (fun y₀ => evalBiv F x₀ y₀ = 0 ∧ evalBiv Fy x₀ y₀ ≠ 0)
    have hSimple_card_sum : SimplePts.card = ∑ x₀ : ZMod q, (SimpleY x₀).card := by
      have hbij : SimplePts =
          (Finset.univ : Finset (ZMod q)).biUnion
            (fun x₀ => (SimpleY x₀).image (fun y₀ => (x₀, y₀))) := by
        ext ⟨x₀, y₀⟩
        simp [SimplePts, SimpleY]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod q)) : Set (ZMod q))
          (fun x₀ => (SimpleY x₀).image (fun y₀ => (x₀, y₀))) := by
        intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨y₁, _, rfl⟩
        rcases hp₂ with ⟨y₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
      rw [hbij, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      exact Finset.card_image_of_injective _ (fun u₁ u₂ hu => (Prod.mk.inj hu).2)
    have hSimple_mul_J : SimplePts.card * J ≤ d * (a + q * b) := by
      rw [hSimple_card_sum, Finset.sum_mul]
      have hfiber_le : ∀ x₀ : ZMod q,
          (SimpleY x₀).card * J ≤ (p1_shiftHom x₀ R_Psi).order.toNat := by
        intro x₀
        let y_lift (y₀ : ZMod q) : PowerSeries (ZMod q) :=
          if hy : y₀ ∈ SimpleY x₀ then
            Classical.choose
              (p1_lift_simple_root F hMonic x₀ y₀
                (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2)
          else 0
        have hy_spec : ∀ y₀ ∈ SimpleY x₀,
            p1_evalBranch x₀ (y_lift y₀) F = 0 ∧
              PowerSeries.constantCoeff (y_lift y₀) = y₀ := by
          intro y₀ hy₀
          dsimp only [y_lift]
          rw [dite_eq_left hy₀]
          exact Classical.choose_spec
            (p1_lift_simple_root F hMonic x₀ y₀
              (Finset.mem_filter.mp hy₀).2.1 (Finset.mem_filter.mp hy₀).2.2)
        have hfib := p1_fiber_branch_orders_le hMonic hDegY hPsi_deg x₀
          (p1_shiftHom_ne_zero x₀ hRPsi_ne) (SimpleY x₀) y_lift
          (fun y₀ hy₀ => (hy_spec y₀ hy₀).1)
          (fun y₀ hy₀ => (hy_spec y₀ hy₀).2)
        have hJ_each : ∀ y₀ ∈ SimpleY x₀,
            J ≤ (p1_evalBranch x₀ (y_lift y₀) Psi).order.toNat := by
          intro y₀ hy₀
          exact hbranch_vanish x₀ y₀ (y_lift y₀)
            (hy_spec y₀ hy₀).1 (hy_spec y₀ hy₀).2 (Finset.mem_filter.mp hy₀).2.2
        calc
          (SimpleY x₀).card * J = ∑ _y₀ ∈ SimpleY x₀, J := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ y₀ ∈ SimpleY x₀, (p1_evalBranch x₀ (y_lift y₀) Psi).order.toNat :=
            Finset.sum_le_sum hJ_each
          _ ≤ (p1_shiftHom x₀ R_Psi).order.toNat := hfib.2
      calc
        ∑ x₀ : ZMod q, (SimpleY x₀).card * J
          ≤ ∑ x₀ : ZMod q, (p1_shiftHom x₀ R_Psi).order.toNat :=
            Finset.sum_le_sum (fun x₀ _ => hfiber_le x₀)
        _ ≤ R_Psi.natDegree :=
            p1_sum_exp_le_natDegree_of_pow_dvd Finset.univ
              (fun x₀ => (p1_shiftHom x₀ R_Psi).order.toNat) R_Psi hRPsi_ne
              (fun x₀ _ => p1_X_sub_C_pow_dvd_of_shiftHom x₀ R_Psi)
        _ ≤ d * (a + q * b) := hRPsi_deg
    exact p1_final_real_bound hd (by omega) (by omega) h16_le_q hq_le_8dJ hdb_hi
      hSimple_mul_J hSing_card
  · have hSimple_empty : SimplePts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSimple_ne
    have hSimple_zero : SimplePts.card * J ≤ d * (J ^ 2 + q * b) := by
      simp [hSimple_empty]
    exact p1_final_real_bound hd (by omega) (by omega) h16_le_q hq_le_8dJ hdb_hi
      hSimple_zero hSing_card

end BenderTrack1
