import Mathlib

namespace Conjectures.Goldbach

/-!
# Wave 152-B: arbitrary-degree trace Parseval, monic-cylinder divisor count and Moebius
# cancellation, squarefree density, Moore determinant, Gowers Cauchy-Schwarz and the
# Frobenius squarefree shift law

Six machine-checked statements, each with a complete proof and no placeholder.

1. `F2tGeneralDegTraceParseval`: trace surjectivity for every degree and the CRT product
   trace Parseval identity.
2. `F2tMonicCylinderDivisorCount`: the exact divisor count in the monic cylinder and the
   unconditional Moebius cancellation in every degree at least two.
3. `F2tSquarefreeMonicDensity`: the squarefree monic density `2 ^ (d - 1)`.
4. `F2tMooreDetSharpPerm`: the shifted hypercube sum at the sharp degree equals the
   permanent, with the explicit product form for `s = 2` and `s = 3`.
5. `F2tGowersU2LeU3Cauchy`: the Gowers box-norm Cauchy-Schwarz monotonicity.
6. `F2tFrobeniusSquarefreeShift`: the characteristic-two Frobenius squarefree shift law.
-/


/-! ## Section A: the monic cylinder and the degree box (tasks 2 and 3) -/

/-! ## Task 2 helpers -/

/-- The coefficient of a finite sum of polynomials is the sum of the coefficients. -/
private lemma coeff_finset_sum' {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]

/-- The monic cylinder of degree `d`, indexed by the coefficient vector. -/
private noncomputable def monicBox (d : ℕ) (c : Fin d → ZMod 2) : Polynomial (ZMod 2) :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- The degree box of polynomials of degree at most `m`. -/
private noncomputable def degBox (m : ℕ) (c : Fin (m + 1) → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- The coefficients of the monic cylinder. -/
private lemma monicBox_coeff (d : ℕ) (c : Fin d → ZMod 2) (n : ℕ) :
    (monicBox d c).coeff n =
      (if n = d then (1 : ZMod 2) else 0) + ∑ j : Fin d, c j * (if n = (j : ℕ) then 1 else 0) := by
  simp only [monicBox, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum',
    Polynomial.coeff_C_mul]

/-- The monic cylinder has degree exactly `d`. -/
private lemma monicBox_natDegree (d : ℕ) (c : Fin d → ZMod 2) :
    (monicBox d c).natDegree = d := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [monicBox_coeff]
    have h1 : (if n = d then (1 : ZMod 2) else 0) = 0 := by
      have hne : n ≠ d := by omega
      simp [hne]
    have h2 : (∑ j : Fin d, c j * (if n = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : n ≠ (j : ℕ) := by omega
      simp [hne]
    rw [h1, h2, add_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [monicBox_coeff]
    have h1 : (if d = d then (1 : ZMod 2) else 0) = 1 := by simp
    have h2 : (∑ j : Fin d, c j * (if d = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : d ≠ (j : ℕ) := by omega
      simp [hne]
    rw [h1, h2, add_zero]
    exact one_ne_zero

/-- The monic cylinder consists of monic polynomials. -/
private lemma monicBox_monic (d : ℕ) (c : Fin d → ZMod 2) : (monicBox d c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, monicBox_natDegree, monicBox_coeff]
  have h1 : (if d = d then (1 : ZMod 2) else 0) = 1 := by simp
  have h2 : (∑ j : Fin d, c j * (if d = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : d ≠ (j : ℕ) := by omega
    simp [hne]
  rw [h1, h2, add_zero]

/-- The coefficient below the leading one recovers the cylinder parameter. -/
private lemma monicBox_coeff_lt (d : ℕ) (c : Fin d → ZMod 2) (j : Fin d) :
    (monicBox d c).coeff (j : ℕ) = c j := by
  rw [monicBox_coeff]
  have h1 : (if (j : ℕ) = d then (1 : ZMod 2) else 0) = 0 := by
    have hne : (j : ℕ) ≠ d := by omega
    simp [hne]
  rw [h1, zero_add, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The monic cylinder map is injective. -/
private lemma monicBox_injective (d : ℕ) : Function.Injective (monicBox d) := by
  intro c c' h
  ext j
  have h1 := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff (j : ℕ)) h
  rw [monicBox_coeff_lt, monicBox_coeff_lt] at h1
  exact h1

/-- The monic cylinder of a monic polynomial of degree `d` is the polynomial itself. -/
private lemma monicBox_of_monic (d : ℕ) (Q : Polynomial (ZMod 2)) (hQ : Q.Monic)
    (hd : Q.natDegree = d) : monicBox d (fun j => Q.coeff (j : ℕ)) = Q := by
  ext n
  rw [monicBox_coeff]
  by_cases hn : n < d
  · have h1 : (if n = d then (1 : ZMod 2) else 0) = 0 := by
      have hne : n ≠ d := by omega
      simp [hne]
    rw [h1, zero_add, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · by_cases hnd : n = d
    · have h1 : (if n = d then (1 : ZMod 2) else 0) = 1 := by simp [hnd]
      have h2 : (∑ j : Fin d, Q.coeff (j : ℕ) * (if n = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : n ≠ (j : ℕ) := by omega
        simp [hne]
      rw [h1, h2, add_zero]
      have hlc : Q.coeff n = 1 := by
        have hl : Q.leadingCoeff = 1 := hQ
        rw [Polynomial.leadingCoeff, hd] at hl
        rwa [← hnd] at hl
      exact hlc.symm
    · have h1 : (if n = d then (1 : ZMod 2) else 0) = 0 := by simp [hnd]
      have h2 : (∑ j : Fin d, Q.coeff (j : ℕ) * (if n = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : n ≠ (j : ℕ) := by omega
        simp [hne]
      rw [h1, h2, add_zero]
      have h3 : Q.natDegree < n := by omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt h3).symm

/-- Every monic polynomial of degree `d` lies in the monic cylinder. -/
private lemma mem_monicBox (d : ℕ) (F : Polynomial (ZMod 2)) (hF : F.Monic)
    (hd : F.natDegree = d) : F ∈ Finset.univ.image (monicBox d) :=
  Finset.mem_image.mpr ⟨fun j => F.coeff (j : ℕ), Finset.mem_univ _, monicBox_of_monic d F hF hd⟩

/-- Existence form of the monic cylinder membership. -/
private lemma mem_monicBox' (d : ℕ) (F : Polynomial (ZMod 2)) (hF : F.Monic)
    (hd : F.natDegree = d) : ∃ c : Fin d → ZMod 2, monicBox d c = F := by
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (mem_monicBox d F hF hd)
  exact ⟨c, hc⟩

/-- The monic cylinder has `2 ^ d` elements. -/
private lemma card_monicBox (d : ℕ) : (Finset.univ.image (monicBox d)).card = 2 ^ d := by
  rw [Finset.card_image_of_injective _ (monicBox_injective d), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- The degree box has degree at most `m`. -/
private lemma degBox_natDegree_le (m : ℕ) (c : Fin (m + 1) → ZMod 2) :
    (degBox m c).natDegree ≤ m := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le m, fun j _ => ?_⟩
  dsimp only [Function.comp]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  omega

/-- Every polynomial of degree at most `m` lies in the degree box. -/
private lemma mem_degBox (m : ℕ) (D : Polynomial (ZMod 2)) (hD : D.natDegree ≤ m) :
    D ∈ Finset.univ.image (degBox m) := by
  refine Finset.mem_image.mpr ⟨fun j => D.coeff (j : ℕ), Finset.mem_univ _, ?_⟩
  ext n
  simp only [degBox]
  rw [coeff_finset_sum']
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < m + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have h0 : D.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : n ≠ (j : ℕ) := by omega
    simp [hne]

/-- Existence form of the degree box membership. -/
private lemma mem_degBox' (m : ℕ) (D : Polynomial (ZMod 2)) (hD : D.natDegree ≤ m) :
    ∃ c : Fin (m + 1) → ZMod 2, degBox m c = D := by
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (mem_degBox m D hD)
  exact ⟨c, hc⟩

/-- Over the field with two elements every nonzero polynomial is monic. -/
private lemma monic_of_ne_zero (D : Polynomial (ZMod 2)) (hD : D ≠ 0) : D.Monic := by
  rw [Polynomial.Monic]
  have h1 : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD
  have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact h2 _ h1

/-- The exact divisor count in the monic cylinder. -/
private lemma divisor_count (d : ℕ) (D : Polynomial (ZMod 2)) (hD : D.Monic)
    (hdeg : D.natDegree ≤ d) :
    (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _)
      (Finset.univ.image (monicBox d))).card = 2 ^ (d - D.natDegree) := by
  set e := D.natDegree
  have hD0 : D ≠ 0 := hD.ne_zero
  have hset : @Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _)
      (Finset.univ.image (monicBox d)) =
      (Finset.univ.image (monicBox (d - e))).image (fun Q => D * Q) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c, rfl⟩, hdvd⟩
      obtain ⟨Q, hQ⟩ := hdvd
      have hQ0 : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ
        exact (monicBox_monic d c).ne_zero hQ
      have hQdeg : Q.natDegree = d - e := by
        have hmul : (monicBox d c).natDegree = D.natDegree + Q.natDegree := by
          rw [hQ]
          exact Polynomial.natDegree_mul hD0 hQ0
        rw [monicBox_natDegree] at hmul
        omega
      have hQmon : Q.Monic := by
        have hmul : (D * Q).Monic := by
          rw [← hQ]
          exact monicBox_monic d c
        exact hD.of_mul_monic_left hmul
      refine ⟨monicBox (d - e) (fun j => Q.coeff (j : ℕ)), ?_, ?_⟩
      · exact ⟨fun j => Q.coeff (j : ℕ), rfl⟩
      · rw [monicBox_of_monic (d - e) Q hQmon hQdeg, hQ]
    · rintro ⟨Q, hQmem, rfl⟩
      obtain ⟨c, rfl⟩ := hQmem
      have hQc : (monicBox (d - e) c).natDegree = d - e := monicBox_natDegree (d - e) c
      have hQmon : (monicBox (d - e) c).Monic := monicBox_monic (d - e) c
      have hmon : (D * monicBox (d - e) c).Monic := hD.mul hQmon
      have hdeg' : (D * monicBox (d - e) c).natDegree = d := by
        rw [Polynomial.natDegree_mul hD0 (hQmon.ne_zero), hQc]
        omega
      exact ⟨mem_monicBox' d (D * monicBox (d - e) c) hmon hdeg', dvd_mul_right D _⟩
  have hinj : Function.Injective (fun Q : Polynomial (ZMod 2) => D * Q) := by
    intro Q₁ Q₂ h
    exact mul_left_cancel₀ hD0 h
  rw [hset, Finset.card_image_of_injective _ hinj, card_monicBox]

/-- The sign-reversing involution for the divisor sum. -/
private lemma sum_moebius_dvd (F : Polynomial (ZMod 2)) (hF0 : F ≠ 0) (hF1 : F ≠ 1)
    (S : Finset (Polynomial (ZMod 2))) (hS : ∀ D, D ∣ F → D ∈ S) :
    (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F) (Classical.decPred _) S,
      UniqueFactorizationMonoid.moebius D) = 0 := by
  have hnu : ¬ IsUnit F := by
    intro hu
    obtain ⟨u, hu'⟩ := hu
    have hF' : F * (↑u⁻¹ : Polynomial (ZMod 2)) = 1 := by
      rw [← hu', Units.mul_inv]
    have hdeg : F.natDegree + (↑u⁻¹ : Polynomial (ZMod 2)).natDegree = 0 := by
      have h := Polynomial.natDegree_mul hF0 (by
        intro h
        have h' : (↑u⁻¹ : Polynomial (ZMod 2)) = 0 := h
        rw [h', mul_zero] at hF'
        exact zero_ne_one hF')
      rw [hF', Polynomial.natDegree_one] at h
      exact h.symm
    have hd0 : F.natDegree = 0 := by omega
    have hC : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc : F.coeff 0 * (↑u⁻¹ : Polynomial (ZMod 2)).coeff 0 = 1 := by
      have h := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 0) hF'
      simp only [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        Polynomial.coeff_one] at h
      exact h
    have hc1 : F.coeff 0 = 1 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (F.coeff 0) with h | h
      · rw [h, zero_mul] at hc
        exact absurd hc zero_ne_one
      · exact h
    rw [hC, hc1, map_one] at hF1
    exact hF1 rfl
  obtain ⟨P, hP, hPF⟩ := WfDvdMonoid.exists_irreducible_factor hnu hF0
  set A := @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F ∧ Squarefree D)
    (Classical.decPred _) S
  have hA : ∀ D, D ∈ A ↔ D ∈ S ∧ D ∣ F ∧ Squarefree D := by
    intro D
    simp [A, Finset.mem_filter]
  set A₁ := @Finset.filter (Polynomial (ZMod 2)) (fun D => ¬ P ∣ D) (Classical.decPred _) A
  set A₂ := @Finset.filter (Polynomial (ZMod 2)) (fun D => P ∣ D) (Classical.decPred _) A
  have hA₁ : ∀ D, D ∈ A₁ ↔ D ∈ A ∧ ¬ P ∣ D := by
    intro D
    simp [A₁, Finset.mem_filter]
  have hA₂ : ∀ D, D ∈ A₂ ↔ D ∈ A ∧ P ∣ D := by
    intro D
    simp [A₂, Finset.mem_filter]
  have hsum : (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F)
      (Classical.decPred _) S, UniqueFactorizationMonoid.moebius D) = ∑ D ∈ A,
      UniqueFactorizationMonoid.moebius D := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    rcases Classical.em (Squarefree D) with hsq | hsq
    · rcases Classical.em (D ∣ F) with hdvd | hdvd
      · simp [hdvd, hsq]
      · simp [hdvd]
    · rcases Classical.em (D ∣ F) with hdvd | hdvd
      · simp [hdvd, hsq]
      · simp [hdvd]
  have hsplit : (∑ D ∈ A, UniqueFactorizationMonoid.moebius D) =
      (∑ D ∈ A₁, UniqueFactorizationMonoid.moebius D) +
        (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) := by
    have hA_union : A = A₁ ∪ A₂ := by
      ext D
      simp only [Finset.mem_union, hA₁, hA₂]
      rcases Classical.em (P ∣ D) with h | h
      · simp [h]
      · simp [h]
    have hA_disj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      exact ((hA₁ D).mp h1).2 ((hA₂ D).mp h2).2
    rw [hA_union, Finset.sum_union hA_disj]
  have hbij : (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) := by
    symm
    refine Finset.sum_bij (fun D _ => D * P) ?_ ?_ ?_ ?_
    · intro D hD
      have hD' := (hA₁ D).mp hD
      have hDA := (hA D).mp hD'.1
      have hnp : ¬ P ∣ D := hD'.2
      have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hnp).symm
      have hsq : Squarefree D := hDA.2.2
      have hdvd : D * P ∣ F := hrel.mul_dvd hDA.2.1 hPF
      refine (hA₂ (D * P)).mpr ⟨(hA (D * P)).mpr ⟨hS _ hdvd, hdvd, ?_⟩, ?_⟩
      · rw [squarefree_mul_iff]
        exact ⟨hrel, hsq, hP.squarefree⟩
      · exact ⟨D, by ring⟩
    · intro D₁ _ D₂ _ h
      exact mul_right_cancel₀ hP.ne_zero h
    · intro E hE
      have hE' := (hA₂ E).mp hE
      have hEA := (hA E).mp hE'.1
      obtain ⟨D, hD⟩ := hE'.2
      have hsqE : Squarefree E := hEA.2.2
      have hdvdE : E ∣ F := hEA.2.1
      have hD_sq : Squarefree D :=
        hsqE.squarefree_of_dvd (by rw [hD]; exact dvd_mul_left D P)
      have hD_dvd : D ∣ F := by
        rw [hD] at hdvdE
        exact dvd_trans (dvd_mul_left D P) hdvdE
      have hnp : ¬ P ∣ D := by
        intro hp
        have hP2 : P * P ∣ E := by
          obtain ⟨c, hc⟩ := hp
          refine ⟨c, ?_⟩
          rw [hD, hc]
          ring
        exact hP.not_isUnit (hsqE P hP2)
      refine ⟨D, (hA₁ D).mpr ⟨(hA D).mpr ⟨hS _ hD_dvd, hD_dvd, hD_sq⟩, hnp⟩, ?_⟩
      rw [hD, mul_comm]
    · intro D _
      rfl
  rw [hsum, hsplit, hbij]
  have hneg : ∀ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) =
      - UniqueFactorizationMonoid.moebius D := by
    intro D hD
    have hD' := (hA₁ D).mp hD
    have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hD'.2).symm
    rw [hrel.moebius_mul, hP.moebius_eq, mul_neg_one]
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]

/-- The double-count identity: the weighted divisor sum over the degree box vanishes. -/
private lemma box_sum_zero (m : ℕ) (hm : 1 ≤ m) :
    (∑ D ∈ Finset.univ.image (degBox m), UniqueFactorizationMonoid.moebius D *
      2 ^ (m - D.natDegree)) = 0 := by
  set A := Finset.univ.image (monicBox m)
  set B := Finset.univ.image (degBox m)
  have h1 : (∑ F ∈ A, ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F)
      (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) = 0 := by
    refine Finset.sum_eq_zero fun F hF => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
    have hF0 : monicBox m c ≠ 0 := (monicBox_monic m c).ne_zero
    have hF1 : monicBox m c ≠ 1 := by
      intro h
      have hdeg := monicBox_natDegree m c
      rw [h, Polynomial.natDegree_one] at hdeg
      omega
    exact sum_moebius_dvd (monicBox m c) hF0 hF1 B (fun D hD => by
      have hle := Polynomial.natDegree_le_of_dvd hD hF0
      rw [monicBox_natDegree m c] at hle
      exact mem_degBox m D hle)
  have h2 : (∑ F ∈ A, ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F)
      (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _) A).card := by
    classical
    have hswap : ∀ F ∈ A, (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F)
        (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) =
        ∑ D ∈ B, if D ∣ F then UniqueFactorizationMonoid.moebius D else 0 := by
      intro F _
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hcf : (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _) A).card =
        ∑ F ∈ A, if D ∣ F then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
    rw [hcf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs <;> ring
  have h3 : (∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _) A).card) = 0 :=
    h2.symm.trans h1
  have h4 : (∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _) A).card) =
      ∑ D ∈ B, UniqueFactorizationMonoid.moebius D * 2 ^ (m - D.natDegree) := by
    refine Finset.sum_congr rfl fun D hD => ?_
    by_cases h0 : D = 0
    · subst h0
      rw [UniqueFactorizationMonoid.moebius_zero, zero_mul, zero_mul]
    · have hle : D.natDegree ≤ m := by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
        exact degBox_natDegree_le m c
      rw [divisor_count m D (monic_of_ne_zero D h0) hle]
      push_cast
      rfl
  rw [h4] at h3
  exact h3

/-- Splitting the degree box one degree up. -/
private lemma box_split (m : ℕ) :
    (∑ D ∈ Finset.univ.image (degBox (m + 1)), UniqueFactorizationMonoid.moebius D *
      2 ^ (m + 1 - D.natDegree)) =
    2 * (∑ D ∈ Finset.univ.image (degBox m), UniqueFactorizationMonoid.moebius D *
      2 ^ (m - D.natDegree)) +
      (∑ F ∈ Finset.univ.image (monicBox (m + 1)), UniqueFactorizationMonoid.moebius F) := by
  have hunion : Finset.univ.image (degBox (m + 1)) =
      Finset.univ.image (degBox m) ∪ Finset.univ.image (monicBox (m + 1)) := by
    ext D
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hD
      obtain ⟨c, rfl⟩ := hD
      have hdeg := degBox_natDegree_le (m + 1) c
      by_cases h : (degBox (m + 1) c).natDegree ≤ m
      · left
        exact mem_degBox' m (degBox (m + 1) c) h
      · right
        have hd : (degBox (m + 1) c).natDegree = m + 1 := by omega
        have h0 : degBox (m + 1) c ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hd
          omega
        exact mem_monicBox' (m + 1) (degBox (m + 1) c) (monic_of_ne_zero _ h0) hd
    · rintro (hD | hD)
      · obtain ⟨c, rfl⟩ := hD
        have hdeg := degBox_natDegree_le m c
        exact mem_degBox' (m + 1) (degBox m c) (by omega)
      · obtain ⟨c, rfl⟩ := hD
        have hdeg := monicBox_natDegree (m + 1) c
        exact mem_degBox' (m + 1) (monicBox (m + 1) c) (by omega)
  have hdisj : Disjoint (Finset.univ.image (degBox m))
      (Finset.univ.image (monicBox (m + 1))) := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp h2
    have hdeg1 := degBox_natDegree_le m c
    have hdeg2 : (monicBox (m + 1) c').natDegree = m + 1 := monicBox_natDegree (m + 1) c'
    rw [hc'] at hdeg2
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
    have hdeg := degBox_natDegree_le m c
    have h1 : m + 1 - (degBox m c).natDegree = (m - (degBox m c).natDegree) + 1 := by omega
    rw [h1, pow_succ]
    ring
  · refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
    have hdeg := monicBox_natDegree (m + 1) c
    rw [hdeg, Nat.sub_self, pow_zero, mul_one]

/-- The arithmetic Moebius sum over the monic cylinder vanishes in every degree at least two. -/
private lemma moebius_monic_sum (d : ℕ) (hd : 2 ≤ d) :
    (∑ F ∈ Finset.univ.image (monicBox d), UniqueFactorizationMonoid.moebius F) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have h1 := box_sum_zero (m + 1) (by omega)
  have h2 := box_sum_zero m hm
  have h3 := box_split m
  rw [h1, h2] at h3
  linarith

/-! ## Section B: task 2, the divisor count and the Moebius cancellation -/

theorem F2tMonicCylinderDivisorCount :
    (∀ (d : ℕ) (D : Polynomial (ZMod 2)), D.Monic → D.natDegree ≤ d →
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _)
        (Finset.univ.image (fun c : Fin d → ZMod 2 =>
          Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)))).card =
        2 ^ (d - D.natDegree)) ∧
    (∀ (d : ℕ), 2 ≤ d →
      ∑ F ∈ Finset.univ.image (fun c : Fin d → ZMod 2 =>
        Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)),
        UniqueFactorizationMonoid.moebius F = 0) := by
  refine ⟨?_, ?_⟩
  · intro d D hD hdeg
    exact divisor_count d D hD hdeg
  · intro d hd
    exact moebius_monic_sum d hd

/-! ## Section C: task 3, the squarefree monic density -/

/-! ## Task 3 helpers -/

/-- The sum over the two elements of the field with two elements. -/
private lemma zmod2_sum {R : Type*} [AddCommMonoid R] (g : ZMod 2 → R) :
    (∑ x : ZMod 2, g x) = g 0 + g 1 := by
  have hbij : Function.Bijective (fun b : Bool => if b then (1 : ZMod 2) else 0) := by
    constructor
    · intro b₁ b₂ h
      cases b₁ <;> cases b₂ <;> simp at h ⊢
    · intro x
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x with h | h
      · exact ⟨false, by simp [h]⟩
      · exact ⟨true, by simp [h]⟩
  have h := (Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun b : Bool => g (if b then 1 else 0))
    (fun x : ZMod 2 => g x) (fun _ => rfl)).symm
  rw [h, Fintype.sum_bool]
  exact add_comm _ _

/-- The degree box of degree zero consists of the two constants. -/
private lemma sum_degBox_zero {R : Type*} [AddCommMonoid R] (g : Polynomial (ZMod 2) → R) :
    (∑ D ∈ Finset.univ.image (degBox 0), g D) = g 0 + g 1 := by
  have hdeg0 : ∀ c : Fin 1 → ZMod 2, degBox 0 c = Polynomial.C (c 0) := by
    intro c
    simp [degBox]
  have hinj : Function.Injective (degBox 0) := by
    intro c c' h
    have h1 : Polynomial.C (c 0) = Polynomial.C (c' 0) := by
      rw [← hdeg0 c, ← hdeg0 c', h]
    have h2 : c 0 = c' 0 := Polynomial.C_inj.mp h1
    ext j
    rw [Fin.eq_zero j]
    exact h2
  rw [Finset.sum_image (fun c _ c' _ h => hinj h)]
  simp_rw [hdeg0]
  have hsum : (∑ c : Fin 1 → ZMod 2, g (Polynomial.C (c 0))) =
      ∑ x : ZMod 2, g (Polynomial.C x) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _ _ ?_
    intro c
    simp
  rw [hsum, zmod2_sum]
  have h0 : (Polynomial.C (0 : ZMod 2)) = 0 := map_zero _
  have h1 : (Polynomial.C (1 : ZMod 2)) = 1 := map_one _
  rw [h0, h1]

/-- The weighted divisor sum at degree zero. -/
private lemma box_sum_at_zero :
    (∑ D ∈ Finset.univ.image (degBox 0), UniqueFactorizationMonoid.moebius D *
      2 ^ (0 - D.natDegree)) = 1 := by
  rw [sum_degBox_zero]
  have h0 : (0 : Polynomial (ZMod 2)).natDegree = 0 := Polynomial.natDegree_zero
  have h1 : (1 : Polynomial (ZMod 2)).natDegree = 0 := Polynomial.natDegree_one
  rw [h0, h1, UniqueFactorizationMonoid.moebius_zero, UniqueFactorizationMonoid.moebius_one]
  norm_num

/-- The weighted divisor sum over the degree box of degree zero with the square weight. -/
private lemma weight_at_zero (d : ℕ) :
    (∑ D ∈ Finset.univ.image (degBox 0), UniqueFactorizationMonoid.moebius D *
      2 ^ (d - 2 * D.natDegree)) = 2 ^ d := by
  rw [sum_degBox_zero]
  have h0 : (0 : Polynomial (ZMod 2)).natDegree = 0 := Polynomial.natDegree_zero
  have h1 : (1 : Polynomial (ZMod 2)).natDegree = 0 := Polynomial.natDegree_one
  rw [h0, h1, UniqueFactorizationMonoid.moebius_zero, UniqueFactorizationMonoid.moebius_one]
  simp

/-- The Moebius sum over the monic cylinder of degree one. -/
private lemma moebius_monic_sum_one :
    (∑ F ∈ Finset.univ.image (monicBox 1), UniqueFactorizationMonoid.moebius F) = -2 := by
  have h1 := box_sum_zero 1 (by omega)
  have h2 := box_split 0
  have h3 := box_sum_at_zero
  rw [h1, h3] at h2
  linarith

/-- Splitting the square-weighted sum one degree up. -/
private lemma weight_split (d m : ℕ) :
    (∑ D ∈ Finset.univ.image (degBox (m + 1)), UniqueFactorizationMonoid.moebius D *
      2 ^ (d - 2 * D.natDegree)) =
    (∑ D ∈ Finset.univ.image (degBox m), UniqueFactorizationMonoid.moebius D *
      2 ^ (d - 2 * D.natDegree)) +
      2 ^ (d - 2 * (m + 1)) * (∑ F ∈ Finset.univ.image (monicBox (m + 1)),
        UniqueFactorizationMonoid.moebius F) := by
  have hunion : Finset.univ.image (degBox (m + 1)) =
      Finset.univ.image (degBox m) ∪ Finset.univ.image (monicBox (m + 1)) := by
    ext D
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hD
      obtain ⟨c, rfl⟩ := hD
      have hdeg := degBox_natDegree_le (m + 1) c
      by_cases h : (degBox (m + 1) c).natDegree ≤ m
      · left
        exact mem_degBox' m (degBox (m + 1) c) h
      · right
        have hd : (degBox (m + 1) c).natDegree = m + 1 := by omega
        have h0 : degBox (m + 1) c ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hd
          omega
        exact mem_monicBox' (m + 1) (degBox (m + 1) c) (monic_of_ne_zero _ h0) hd
    · rintro (hD | hD)
      · obtain ⟨c, rfl⟩ := hD
        have hdeg := degBox_natDegree_le m c
        exact mem_degBox' (m + 1) (degBox m c) (by omega)
      · obtain ⟨c, rfl⟩ := hD
        have hdeg := monicBox_natDegree (m + 1) c
        exact mem_degBox' (m + 1) (monicBox (m + 1) c) (by omega)
  have hdisj : Disjoint (Finset.univ.image (degBox m))
      (Finset.univ.image (monicBox (m + 1))) := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp h2
    have hdeg1 := degBox_natDegree_le m c
    have hdeg2 : (monicBox (m + 1) c').natDegree = m + 1 := monicBox_natDegree (m + 1) c'
    rw [hc'] at hdeg2
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
    have hdeg := monicBox_natDegree (m + 1) c
    rw [hdeg]
    ring

/-- The sign-reversing involution for the square-divisor sieve sum. -/
private lemma sum_moebius_sq_dvd (F : Polynomial (ZMod 2)) (_hF : F ≠ 0)
    (S : Finset (Polynomial (ZMod 2))) (hS : ∀ D, D ^ 2 ∣ F → D ∈ S)
    (P : Polynomial (ZMod 2)) (hP : Irreducible P) (hPF : P ^ 2 ∣ F) :
    (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _) S,
      UniqueFactorizationMonoid.moebius D) = 0 := by
  set A := @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F ∧ Squarefree D)
    (Classical.decPred _) S
  have hA : ∀ D, D ∈ A ↔ D ∈ S ∧ D ^ 2 ∣ F ∧ Squarefree D := by
    intro D
    simp [A, Finset.mem_filter]
  set A₁ := @Finset.filter (Polynomial (ZMod 2)) (fun D => ¬ P ∣ D) (Classical.decPred _) A
  set A₂ := @Finset.filter (Polynomial (ZMod 2)) (fun D => P ∣ D) (Classical.decPred _) A
  have hA₁ : ∀ D, D ∈ A₁ ↔ D ∈ A ∧ ¬ P ∣ D := by
    intro D
    simp [A₁, Finset.mem_filter]
  have hA₂ : ∀ D, D ∈ A₂ ↔ D ∈ A ∧ P ∣ D := by
    intro D
    simp [A₂, Finset.mem_filter]
  have hsum : (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F)
      (Classical.decPred _) S, UniqueFactorizationMonoid.moebius D) = ∑ D ∈ A,
      UniqueFactorizationMonoid.moebius D := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hsq : Squarefree D
    · by_cases hdvd : D ^ 2 ∣ F
      · simp [hdvd, hsq]
      · simp [hdvd]
    · by_cases hdvd : D ^ 2 ∣ F
      · simp [hdvd, hsq]
      · simp [hdvd]
  have hsplit : (∑ D ∈ A, UniqueFactorizationMonoid.moebius D) =
      (∑ D ∈ A₁, UniqueFactorizationMonoid.moebius D) +
        (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) := by
    have hA_union : A = A₁ ∪ A₂ := by
      ext D
      simp only [Finset.mem_union, hA₁, hA₂]
      rcases Classical.em (P ∣ D) with h | h
      · simp [h]
      · simp [h]
    have hA_disj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      exact ((hA₁ D).mp h1).2 ((hA₂ D).mp h2).2
    rw [hA_union, Finset.sum_union hA_disj]
  have hbij : (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) := by
    symm
    refine Finset.sum_bij (fun D _ => D * P) ?_ ?_ ?_ ?_
    · intro D hD
      have hD' := (hA₁ D).mp hD
      have hDA := (hA D).mp hD'.1
      have hnp : ¬ P ∣ D := hD'.2
      have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hnp).symm
      have hsq : Squarefree D := hDA.2.2
      have hdvd : (D * P) ^ 2 ∣ F := by
        have h1 : (D * P) ^ 2 = D ^ 2 * P ^ 2 := by ring
        rw [h1]
        have hrel2 : IsRelPrime (D ^ 2) (P ^ 2) := by
          have h2 : D ^ 2 = D * D := by ring
          have h3 : P ^ 2 = P * P := by ring
          rw [h2, h3]
          exact (hrel.mul_right hrel).mul_left (hrel.mul_right hrel)
        exact hrel2.mul_dvd hDA.2.1 hPF
      refine (hA₂ (D * P)).mpr ⟨(hA (D * P)).mpr ⟨hS _ hdvd, hdvd, ?_⟩, ?_⟩
      · rw [squarefree_mul_iff]
        exact ⟨hrel, hsq, hP.squarefree⟩
      · exact ⟨D, by ring⟩
    · intro D₁ _ D₂ _ h
      exact mul_right_cancel₀ hP.ne_zero h
    · intro E hE
      have hE' := (hA₂ E).mp hE
      have hEA := (hA E).mp hE'.1
      obtain ⟨D, hD⟩ := hE'.2
      have hsqE : Squarefree E := hEA.2.2
      have hdvdE : E ^ 2 ∣ F := hEA.2.1
      have hD_sq : Squarefree D :=
        hsqE.squarefree_of_dvd (by rw [hD]; exact dvd_mul_left D P)
      have hD_dvd : D ^ 2 ∣ F := by
        have h1 : E ^ 2 = P ^ 2 * D ^ 2 := by rw [hD]; ring
        rw [h1] at hdvdE
        exact dvd_trans (dvd_mul_left (D ^ 2) (P ^ 2)) hdvdE
      have hnp : ¬ P ∣ D := by
        intro hp
        have hP2 : P * P ∣ E := by
          obtain ⟨c, hc⟩ := hp
          refine ⟨c, ?_⟩
          rw [hD, hc]
          ring
        exact hP.not_isUnit (hsqE P hP2)
      refine ⟨D, (hA₁ D).mpr ⟨(hA D).mpr ⟨hS _ hD_dvd, hD_dvd, hD_sq⟩, hnp⟩, ?_⟩
      rw [hD, mul_comm]
    · intro D _
      rfl
  rw [hsum, hsplit, hbij]
  have hneg : ∀ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) =
      - UniqueFactorizationMonoid.moebius D := by
    intro D hD
    have hD' := (hA₁ D).mp hD
    have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hD'.2).symm
    rw [hrel.moebius_mul, hP.moebius_eq, mul_neg_one]
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]

/-- A unit of the polynomial ring over the field with two elements is one. -/
private lemma isUnit_eq_one (D : Polynomial (ZMod 2)) (hu : IsUnit D) : D = 1 := by
  obtain ⟨u, hu'⟩ := hu
  have hD' : D * (↑u⁻¹ : Polynomial (ZMod 2)) = 1 := by
    rw [← hu', Units.mul_inv]
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hD'
    exact zero_ne_one hD'
  have hdeg : D.natDegree + (↑u⁻¹ : Polynomial (ZMod 2)).natDegree = 0 := by
    have h := Polynomial.natDegree_mul hD0 (by
      intro h
      have h' : (↑u⁻¹ : Polynomial (ZMod 2)) = 0 := h
      rw [h', mul_zero] at hD'
      exact zero_ne_one hD')
    rw [hD', Polynomial.natDegree_one] at h
    exact h.symm
  have hd0 : D.natDegree = 0 := by omega
  have hC : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc : D.coeff 0 * (↑u⁻¹ : Polynomial (ZMod 2)).coeff 0 = 1 := by
    have h := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 0) hD'
    simp only [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_one] at h
    exact h
  have hc1 : D.coeff 0 = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (D.coeff 0) with h | h
    · rw [h, zero_mul] at hc
      exact absurd hc zero_ne_one
    · exact h
  rw [hC, hc1, map_one]

/-- The square-divisor sieve identity for the Moebius function. -/
private lemma moebius_sq_sieve (m : ℕ) (F : Polynomial (ZMod 2)) (hF0 : F ≠ 0)
    (hFdeg : F.natDegree ≤ 2 * m) :
    (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _)
      (Finset.univ.image (degBox m)), UniqueFactorizationMonoid.moebius D) =
      (UniqueFactorizationMonoid.moebius F) ^ 2 := by
  have hS : ∀ D, D ^ 2 ∣ F → D ∈ Finset.univ.image (degBox m) := by
    intro D hD
    have hD0 : D ≠ 0 := by
      intro h0
      rw [h0] at hD
      obtain ⟨c, hc⟩ := hD
      exact hF0 (by simpa using hc)
    have hle : D.natDegree ≤ m := by
      have h2 : (D ^ 2).natDegree = 2 * D.natDegree := by
        have hlc : D.leadingCoeff ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)
        rw [Polynomial.natDegree_pow' hlc]
      have hle2 : (D ^ 2).natDegree ≤ F.natDegree :=
        Polynomial.natDegree_le_of_dvd hD hF0
      omega
    exact mem_degBox m D hle
  by_cases hsq : Squarefree F
  · have hunit : ∀ D, D ^ 2 ∣ F → D = 1 := by
      intro D hD
      have hD' : D * D ∣ F := by
        rw [← sq]
        exact hD
      exact isUnit_eq_one D (hsq D hD')
    have hfilt : @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _)
        (Finset.univ.image (degBox m)) = {1} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hD⟩
        exact hunit D hD
      · rintro rfl
        exact ⟨hS 1 (by simp), by simp⟩
    rw [hfilt, Finset.sum_singleton, UniqueFactorizationMonoid.moebius_one]
    rw [hsq.moebius_eq, ← pow_mul]
    norm_num
  · have h0 : (UniqueFactorizationMonoid.moebius F) ^ 2 = 0 := by
      rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]
      norm_num
    rw [h0]
    have hns : ∃ P, Irreducible P ∧ P ^ 2 ∣ F := by
      have hex : ∃ x, x * x ∣ F ∧ ¬ IsUnit x := by
        by_contra hall
        exact hsq fun x hx => by
          by_contra hnu
          exact hall ⟨x, hx, hnu⟩
      obtain ⟨x, hx, hnu⟩ := hex
      have hx0 : x ≠ 0 := by
        intro h0'
        rw [h0'] at hx
        obtain ⟨c, hc⟩ := hx
        exact hF0 (by rw [hc]; simp)
      obtain ⟨P, hP, hPx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
      refine ⟨P, hP, ?_⟩
      have hP2 : P ^ 2 ∣ x ^ 2 := pow_dvd_pow_of_dvd hPx 2
      have hx2 : x ^ 2 ∣ F := by
        have h1 : x ^ 2 = x * x := by ring
        rw [h1]
        exact hx
      exact hP2.trans hx2
    obtain ⟨P, hP, hPF⟩ := hns
    exact sum_moebius_sq_dvd F hF0 (Finset.univ.image (degBox m)) hS P hP hPF

/-- The number of squarefree monic polynomials of degree `d` is `2 ^ (d - 1)`. -/
private lemma moebius_sq_monic_sum (d : ℕ) (hd : 2 ≤ d) :
    (∑ F ∈ Finset.univ.image (monicBox d), (UniqueFactorizationMonoid.moebius F) ^ 2) =
      2 ^ (d - 1) := by
  set A := Finset.univ.image (monicBox d)
  set B := Finset.univ.image (degBox d)
  have h1 : (∑ F ∈ A, (UniqueFactorizationMonoid.moebius F) ^ 2) =
      ∑ F ∈ A, ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F)
        (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D := by
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
    have hF0 : monicBox d c ≠ 0 := (monicBox_monic d c).ne_zero
    have hdeg : (monicBox d c).natDegree ≤ 2 * d := by
      rw [monicBox_natDegree]
      omega
    exact (moebius_sq_sieve d (monicBox d c) hF0 hdeg).symm
  have h2 : (∑ F ∈ A, ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F)
      (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card := by
    classical
    have hswap : ∀ F ∈ A, (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F)
        (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) =
        ∑ D ∈ B, if D ^ 2 ∣ F then UniqueFactorizationMonoid.moebius D else 0 := by
      intro F _
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hcf : (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card =
        ∑ F ∈ A, if D ^ 2 ∣ F then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
    rw [hcf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs <;> ring
  have hcount : ∀ D ∈ Finset.univ.image (degBox (d / 2)), D ≠ 0 →
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card =
        2 ^ (d - 2 * D.natDegree) := by
    intro D hD hD0
    have hmon : (D ^ 2).Monic := by
      have hDmon : D.Monic := monic_of_ne_zero D hD0
      exact hDmon.pow 2
    have hdeg2 : (D ^ 2).natDegree = 2 * D.natDegree := by
      have hlc : D.leadingCoeff ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)
      rw [Polynomial.natDegree_pow' hlc]
    have hle : (D ^ 2).natDegree ≤ d := by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
      have hdeg := degBox_natDegree_le (d / 2) c
      omega
    rw [divisor_count d (D ^ 2) hmon hle, hdeg2]
  have hzero : ∀ D ∈ B, D = 0 →
      UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card = 0 := by
    intro D _ hD0
    rw [hD0, UniqueFactorizationMonoid.moebius_zero, zero_mul]
  have h3 : (∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card) =
      ∑ D ∈ Finset.univ.image (degBox (d / 2)), UniqueFactorizationMonoid.moebius D *
        2 ^ (d - 2 * D.natDegree) := by
    have hsub : Finset.univ.image (degBox (d / 2)) ⊆ B := by
      intro D hD
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
      have hdeg := degBox_natDegree_le (d / 2) c
      exact mem_degBox d (degBox (d / 2) c) (by omega)
    have h3a : (∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card) =
        ∑ D ∈ Finset.univ.image (degBox (d / 2)), UniqueFactorizationMonoid.moebius D *
          (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card := by
      refine (Finset.sum_subset hsub ?_).symm
      intro D hD hnot
      by_cases hD0 : D = 0
      · exact hzero D hD hD0
      · have hdeg : D.natDegree ≤ d := by
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
          exact degBox_natDegree_le d c
        have hbig : d < 2 * D.natDegree := by
          by_contra hle
          have hmem : D ∈ Finset.univ.image (degBox (d / 2)) := by
            refine mem_degBox (d / 2) D ?_
            omega
          exact hnot hmem
        have hempty : @Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F)
            (Classical.decPred _) A = ∅ := by
          ext F
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hF, hD2⟩
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
          have hF0 : monicBox d c ≠ 0 := (monicBox_monic d c).ne_zero
          have hle := Polynomial.natDegree_le_of_dvd hD2 hF0
          have hdeg2 : (D ^ 2).natDegree = 2 * D.natDegree := by
            have hlc : D.leadingCoeff ^ 2 ≠ 0 :=
              pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)
            rw [Polynomial.natDegree_pow' hlc]
          rw [monicBox_natDegree, hdeg2] at hle
          omega
        rw [hempty]
        simp
    have h3b : (∑ D ∈ Finset.univ.image (degBox (d / 2)), UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card) =
        ∑ D ∈ Finset.univ.image (degBox (d / 2)), UniqueFactorizationMonoid.moebius D *
          2 ^ (d - 2 * D.natDegree) := by
      refine Finset.sum_congr rfl fun D hD => ?_
      by_cases hD0 : D = 0
      · rw [hD0, UniqueFactorizationMonoid.moebius_zero, zero_mul, zero_mul]
      · rw [hcount D hD hD0]
        push_cast
        rfl
    exact h3a.trans h3b
  rw [h1, h2, h3]
  have hW : ∀ m : ℕ, 1 ≤ m →
      (∑ D ∈ Finset.univ.image (degBox m), UniqueFactorizationMonoid.moebius D *
        2 ^ (d - 2 * D.natDegree)) = 2 ^ (d - 1) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    induction k with
    | zero =>
      have hsplit := weight_split d 0
      rw [weight_at_zero d, moebius_monic_sum_one] at hsplit
      have h1 : (2 : ℤ) ^ (d - 2 * (0 + 1)) * (-2 : ℤ) = -(2 : ℤ) ^ (d - 1) := by
        have h3 : d - 2 * (0 + 1) = d - 2 := by omega
        have h4 : d - 1 = (d - 2) + 1 := by omega
        rw [h3, h4, pow_succ]
        ring
      have h5 : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := by
        have h6 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [h6]
        rw [pow_succ]
        ring
      rw [h1, h5] at hsplit
      linarith
    | succ k ih =>
      have hk : 1 ≤ k + 1 := by omega
      have hsplit := weight_split d (k + 1)
      have hcm : (∑ F ∈ Finset.univ.image (monicBox (k + 1 + 1)),
          UniqueFactorizationMonoid.moebius F) = 0 := moebius_monic_sum (k + 1 + 1) (by omega)
      rw [hcm, mul_zero, add_zero] at hsplit
      have hih := ih hk
      linarith
  have hdh : 1 ≤ d / 2 := by omega
  exact hW (d / 2) hdh

/-- The number of squarefree monic polynomials of degree `d` is `2 ^ (d - 1)`. -/
private lemma squarefree_monic_count (d : ℕ) (hd : 2 ≤ d) :
    (@Finset.filter (Polynomial (ZMod 2)) (fun F => Squarefree F) (Classical.decPred _)
      (Finset.univ.image (monicBox d))).card = 2 ^ (d - 1) := by
  classical
  set A := Finset.univ.image (monicBox d)
  have h1 : ((@Finset.filter (Polynomial (ZMod 2)) (fun F => Squarefree F)
      (Classical.decPred _) A).card : ℤ) = ∑ F ∈ A, if Squarefree F then (1 : ℤ) else 0 := by
    have h : (@Finset.filter (Polynomial (ZMod 2)) (fun F => Squarefree F)
        (Classical.decPred _) A).card = ∑ F ∈ A, if Squarefree F then (1 : ℕ) else 0 := by
      rw [Finset.sum_boole]
      congr 1
    rw [h]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have h2 : (∑ F ∈ A, if Squarefree F then (1 : ℤ) else 0) =
      ∑ F ∈ A, (UniqueFactorizationMonoid.moebius F) ^ 2 := by
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hsq : Squarefree F
    · have h1 : (if Squarefree F then (1 : ℤ) else 0) = 1 := by simp [hsq]
      rw [h1, hsq.moebius_eq, ← pow_mul]
      norm_num
    · have h1 : (if Squarefree F then (1 : ℤ) else 0) = 0 := by simp [hsq]
      rw [h1, UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]
      norm_num
  have hfin : ((@Finset.filter (Polynomial (ZMod 2)) (fun F => Squarefree F)
      (Classical.decPred _) A).card : ℤ) = (2 : ℤ) ^ (d - 1) := by
    rw [h1, h2, moebius_sq_monic_sum d hd]
  exact_mod_cast hfin

theorem F2tSquarefreeMonicDensity :
    (∀ (d : ℕ), 2 ≤ d →
      ∑ F ∈ Finset.univ.image (fun c : Fin d → ZMod 2 =>
        Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)),
        (UniqueFactorizationMonoid.moebius F) ^ 2 = 2 ^ (d - 1)) ∧
    (∀ (d : ℕ), 2 ≤ d →
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => Squarefree F) (Classical.decPred _)
        (Finset.univ.image (fun c : Fin d → ZMod 2 =>
          Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)))).card =
        2 ^ (d - 1)) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    exact moebius_sq_monic_sum d hd
  · intro d hd
    exact squarefree_monic_count d hd

/-! ## Section D: task 1, the arbitrary-degree trace Parseval -/

/-! ## Task 1 helpers -/

/-- The absolute trace sign character on the field with `2 ^ d` elements. -/
private noncomputable def tsign (d : ℕ) [DecidableEq (GaloisField 2 d)] (y : GaloisField 2 d) : ℤ :=
  if (∑ j ∈ Finset.range d, y ^ (2 ^ j)) = 0 then 1 else -1

/-- The Frobenius power `2 ^ d` is the identity on the field with `2 ^ d` elements. -/
private lemma gf_pow_card (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    (y : GaloisField 2 d) : y ^ (2 ^ d) = y := by
  have hcard : Fintype.card (GaloisField 2 d) = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d hd]
  rw [← hcard]
  exact FiniteField.pow_card y

/-- The absolute trace is additive. -/
private lemma tr_add (d : ℕ) (u v : GaloisField 2 d) :
    (∑ j ∈ Finset.range d, (u + v) ^ (2 ^ j)) =
      (∑ j ∈ Finset.range d, u ^ (2 ^ j)) + (∑ j ∈ Finset.range d, v ^ (2 ^ j)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact add_pow_char_pow u v 2 j

/-- In characteristic two the square of a finite sum is the sum of the squares. -/
private lemma sum_sq_char2 {ι : Type*} [DecidableEq ι] (d : ℕ) (S : Finset ι)
    (f : ι → GaloisField 2 d) : (∑ i ∈ S, f i) ^ 2 = ∑ i ∈ S, (f i) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h : (f a + ∑ x ∈ s, f x) ^ 2 = (f a) ^ 2 + (∑ x ∈ s, f x) ^ 2 :=
      (add_pow_char_pow (f a) (∑ x ∈ s, f x) 2 1)
    rw [h, ih]

/-- The absolute trace of a field element is fixed by Frobenius. -/
private lemma tr_sq (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)] (y : GaloisField 2 d) :
    (∑ j ∈ Finset.range d, y ^ (2 ^ j)) ^ 2 = ∑ j ∈ Finset.range d, y ^ (2 ^ j) := by
  rw [sum_sq_char2 d]
  have h1 : (∑ j ∈ Finset.range d, (y ^ (2 ^ j)) ^ 2) =
      ∑ j ∈ Finset.range d, y ^ (2 ^ (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_succ]
  rw [h1]
  have h3 := Finset.sum_range_succ' (fun j => y ^ (2 ^ j)) d
  have h4 := Finset.sum_range_succ (fun j => y ^ (2 ^ j)) d
  simp only [pow_zero, pow_one] at h3
  rw [gf_pow_card d hd y] at h4
  exact add_right_cancel (h3.symm.trans h4)

/-- The absolute trace takes only the values zero and one. -/
private lemma tr_zero_or_one (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    (y : GaloisField 2 d) :
    (∑ j ∈ Finset.range d, y ^ (2 ^ j)) = 0 ∨ (∑ j ∈ Finset.range d, y ^ (2 ^ j)) = 1 := by
  set t : GaloisField 2 d := ∑ j ∈ Finset.range d, y ^ (2 ^ j)
  have hsq : t ^ 2 = t := tr_sq d hd y
  have hmul : t * (t + 1) = 0 := by
    calc t * (t + 1) = t ^ 2 + t := by ring
      _ = t + t := by rw [hsq]
      _ = 0 := CharTwo.add_self_eq_zero t
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · right
    calc t = t + 0 := (add_zero t).symm
      _ = t + (t + 1) := by rw [h1]
      _ = (t + t) + 1 := by ring
      _ = 0 + 1 := by rw [CharTwo.add_self_eq_zero t]
      _ = 1 := zero_add 1

/-- The trace character is multiplicative with respect to addition. -/
private lemma sign_mul (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    [DecidableEq (GaloisField 2 d)] (u v : GaloisField 2 d) :
    tsign d (u + v) = tsign d u * tsign d v := by
  unfold tsign
  rw [tr_add]
  rcases tr_zero_or_one d hd u with hu | hu <;> rcases tr_zero_or_one d hd v with hv | hv
  · simp [hu, hv]
  · have h10 : (0 : GaloisField 2 d) + 1 = 1 := zero_add 1
    simp [hu, hv, h10]
  · have h01 : (1 : GaloisField 2 d) + 0 = 1 := add_zero 1
    simp [hu, hv, h01]
  · have h11 : (1 : GaloisField 2 d) + 1 = 0 := CharTwo.add_self_eq_zero 1
    simp [hu, hv, h11]

/-- The coefficient of a finite sum of polynomials is the sum of the coefficients. -/
private lemma coeff_finset_sum_gf {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]

/-- Surjectivity of the absolute trace for every degree: the trace polynomial has degree
`2 ^ (d - 1) < 2 ^ d`, so it cannot vanish on the whole field. -/
private lemma trace_surj_concrete (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    [DecidableEq (GaloisField 2 d)] :
    ∃ y : GaloisField 2 d, (∑ j ∈ Finset.range d, y ^ (2 ^ j)) = 1 := by
  by_contra hne
  have hzero : ∀ y : GaloisField 2 d, (∑ j ∈ Finset.range d, y ^ (2 ^ j)) = 0 := by
    intro y
    rcases tr_zero_or_one d hd y with h0 | h1
    · exact h0
    · exact False.elim (hne ⟨y, h1⟩)
  set p : Polynomial (GaloisField 2 d) := ∑ j ∈ Finset.range d, Polynomial.X ^ (2 ^ j)
  have heval : ∀ y : GaloisField 2 d, p.eval y = 0 := by
    intro y
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    exact hzero y
  have hcard : Fintype.card (GaloisField 2 d) = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d hd]
  have hle : Finset.fold max 0
      (Polynomial.natDegree ∘ fun j : ℕ => (Polynomial.X : Polynomial (GaloisField 2 d)) ^ (2 ^ j))
      (Finset.range d) ≤ 2 ^ (d - 1) := by
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    dsimp only [Function.comp]
    rw [Polynomial.natDegree_X_pow]
    have hlt : j < d := Finset.mem_range.mp hj
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdeg : p.natDegree < Fintype.card (GaloisField 2 d) := by
    rw [hcard]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    refine lt_of_le_of_lt hle ?_
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hp0 : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p Finset.univ
    (fun y _ => heval y) (by simpa [Finset.card_univ] using hdeg)
  have hsum : (∑ j ∈ Finset.range d,
      (if 2 ^ (d - 1) = 2 ^ j then (1 : GaloisField 2 d) else 0)) = 1 := by
    rw [Finset.sum_eq_single (d - 1)]
    · simp
    · intro j hj hjd
      have hlt : j < d := Finset.mem_range.mp hj
      have hne' : 2 ^ (d - 1) ≠ 2 ^ j := fun h =>
        hjd (Nat.pow_right_injective (by norm_num) h).symm
      simp [hne']
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hcoeff : p.coeff (2 ^ (d - 1)) = 1 := by
    simp only [p, coeff_finset_sum_gf, Polynomial.coeff_X_pow]
    exact hsum
  rw [hp0] at hcoeff
  simp at hcoeff

/-- The algebraic trace over the prime field is surjective for every degree. -/
private lemma trace_surj (d : ℕ) (hd : d ≠ 0) :
    ∃ y : GaloisField 2 d, Algebra.trace (ZMod 2) (GaloisField 2 d) y = 1 := by
  obtain ⟨y, hy⟩ := @trace_surj_concrete d hd (Fintype.ofFinite _) (Classical.decEq _)
  refine ⟨y, ?_⟩
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (GaloisField 2 d) y
  have hcard2 : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [GaloisField.finrank 2 hd, hcard2] at htr
  have htr2 : algebraMap (ZMod 2) (GaloisField 2 d) (Algebra.trace (ZMod 2) (GaloisField 2 d) y) =
      algebraMap (ZMod 2) (GaloisField 2 d) 1 := by
    rw [htr, hy, map_one]
  exact FaithfulSMul.algebraMap_injective (ZMod 2) (GaloisField 2 d) htr2

/-- The sum of the trace character over the whole field vanishes. -/
private lemma sign_sum_zero (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    [DecidableEq (GaloisField 2 d)] : (∑ x : GaloisField 2 d, tsign d x) = 0 := by
  obtain ⟨y, hy⟩ := trace_surj_concrete d hd
  set S : ℤ := ∑ x : GaloisField 2 d, tsign d x
  have hshift : S = ∑ x : GaloisField 2 d, tsign d (x + y) := by
    refine Finset.sum_bij (fun x _ => x + y) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact add_right_cancel h
    · intro z _; refine ⟨z - y, Finset.mem_univ _, by ring⟩
    · intro x _
      have hx : x = x + y + y := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact congr_arg (tsign d) hx
  have hone : tsign d y = -1 := by
    unfold tsign
    rw [hy]
    simp
  have hS : S = -S := by
    calc S = ∑ x : GaloisField 2 d, tsign d (x + y) := hshift
      _ = ∑ x : GaloisField 2 d, tsign d x * tsign d y :=
          Finset.sum_congr rfl fun x _ => sign_mul d hd x y
      _ = ∑ x : GaloisField 2 d, tsign d x * (-1) := by rw [hone]
      _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
  have h2 : (2 : ℤ) * S = 0 := by
    have : S + S = 0 := by linear_combination hS
    linarith
  have hne : (2 : ℤ) ≠ 0 := by decide
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hne
  · exact h

/-- Orthogonality of the trace character. -/
private lemma sign_orth (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    [DecidableEq (GaloisField 2 d)] (c : GaloisField 2 d) :
    (∑ x : GaloisField 2 d, tsign d (x * c)) =
      if c = 0 then (Fintype.card (GaloisField 2 d) : ℤ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [mul_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 : tsign d 0 = 1 := by
      unfold tsign
      simp
    rw [h0, mul_one]
  · simp only [hc, ↓reduceIte]
    have hbij : (∑ x : GaloisField 2 d, tsign d (x * c)) = ∑ y : GaloisField 2 d, tsign d y := by
      refine Finset.sum_bij (fun x _ => x * c) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        calc x₁ = x₁ * c * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
          _ = x₂ * c * c⁻¹ := by rw [h]
          _ = x₂ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
      · intro z _; refine ⟨z * c⁻¹, Finset.mem_univ _, by rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩
      · intro x _; rfl
    rw [hbij]
    exact sign_sum_zero d hd

/-- In characteristic two the sum of two elements vanishes exactly when they are equal. -/
private lemma gf_add_eq_zero_iff (d : ℕ) (a b : GaloisField 2 d) :
    a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + (a + b) := by rw [h]
      _ = (a + a) + b := by ring
      _ = 0 + b := by rw [CharTwo.add_self_eq_zero a]
      _ = b := zero_add b
  · rintro rfl
    exact CharTwo.add_self_eq_zero a

/-- The composite CRT Parseval identity for an abstract family of characters. -/
private lemma crt_plancherel {r : ℕ} (A : Fin r → Type) [∀ i, CommRing (A i)] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (ψ : ∀ i, A i → A i → ℤ)
    (hmul : ∀ i (a x y : A i), ψ i a (x + y) = ψ i a x * ψ i a y)
    (horth : ∀ i (a b : A i), ∑ x : A i, ψ i x (a + b) =
      if a = b then (Fintype.card (A i) : ℤ) else 0)
    (f : (∀ i, A i) → ℤ) :
    ∑ a : ∀ i, A i, (∑ x : ∀ i, A i, f x * ∏ i, ψ i (a i) (x i)) ^ 2 =
      (∏ i, (Fintype.card (A i) : ℤ)) * ∑ x : ∀ i, A i, f x ^ 2 := by
  have horth' : ∀ (a b : ∀ i, A i),
      ∑ x : ∀ i, A i, ∏ i, ψ i (x i) (a i + b i) =
        ∏ i, (if a i = b i then (Fintype.card (A i) : ℤ) else 0) := by
    intro a b
    rw [← Fintype.prod_sum (fun i (x : A i) => ψ i x (a i + b i))]
    refine Finset.prod_congr rfl fun i _ => horth i (a i) (b i)
  have hsq : ∀ a : ∀ i, A i,
      (∑ x : ∀ i, A i, f x * ∏ i, ψ i (a i) (x i)) ^ 2 =
        ∑ x : ∀ i, A i, ∑ y : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hpp : (∏ i, ψ i (a i) (x i)) * (∏ i, ψ i (a i) (y i)) =
        ∏ i, ψ i (a i) (x i + y i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => (hmul i (a i) (x i) (y i)).symm
    calc f x * (∏ i, ψ i (a i) (x i)) * (f y * ∏ i, ψ i (a i) (y i))
        = f x * f y * ((∏ i, ψ i (a i) (x i)) * (∏ i, ψ i (a i) (y i))) := by ring
      _ = f x * f y * ∏ i, ψ i (a i) (x i + y i) := by rw [hpp]
  have hinner : ∀ x : ∀ i, A i,
      (∑ a : ∀ i, A i, ∑ y : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i)) =
        f x * f x * ∏ i, (Fintype.card (A i) : ℤ) := by
    intro x
    rw [Finset.sum_comm]
    have hstep : ∀ y : ∀ i, A i,
        (∑ a : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i)) =
          f x * f y * ∏ i, (if x i = y i then (Fintype.card (A i) : ℤ) else 0) := by
      intro y
      rw [← Finset.mul_sum, horth' x y]
    simp_rw [hstep]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hall
        exact hyx (funext fun i => (not_not.mp (not_exists.mp hall i)).symm)
      have hz : (∏ i, (if x i = y i then (Fintype.card (A i) : ℤ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hz, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem F2tGeneralDegTraceParseval :
    ∀ (r : ℕ) (d : Fin r → ℕ) (_hd : ∀ i, d i ≠ 0),
      let _ : ∀ i, Fintype (GaloisField 2 (d i)) := fun _i => Fintype.ofFinite _
      let _ : ∀ i, DecidableEq (GaloisField 2 (d i)) := fun _i => Classical.decEq _
      (∀ (e : ℕ), e ≠ 0 → ∃ y : GaloisField 2 e, Algebra.trace (ZMod 2) (GaloisField 2 e) y = 1) ∧
      (∀ (i : Fin r) (a x y : GaloisField 2 (d i)),
        (if (∑ j ∈ Finset.range (d i), (a * (x + y)) ^ (2 ^ j)) = 0 then (1 : ℤ) else -1) =
        (if (∑ j ∈ Finset.range (d i), (a * x) ^ (2 ^ j)) = 0 then (1 : ℤ) else -1) *
        (if (∑ j ∈ Finset.range (d i), (a * y) ^ (2 ^ j)) = 0 then (1 : ℤ) else -1)) ∧
      (∀ (i : Fin r) (a b : GaloisField 2 (d i)), a ≠ b →
        ∑ x : GaloisField 2 (d i),
          (if (∑ j ∈ Finset.range (d i), (x * (a + b)) ^ (2 ^ j)) = 0 then (1 : ℤ) else -1) = 0) ∧
      (∀ (f : (∀ i, GaloisField 2 (d i)) → ℤ),
        ∑ a : ∀ i, GaloisField 2 (d i),
          (∑ x : ∀ i, GaloisField 2 (d i), f x *
            ∏ i, (if (∑ j ∈ Finset.range (d i), (a i * x i) ^ (2 ^ j)) = 0 then (1 : ℤ)
              else -1)) ^ 2 =
        (∏ i, (Fintype.card (GaloisField 2 (d i)) : ℤ)) * ∑ x : ∀ i, GaloisField 2 (d i), f x ^ 2) := by
  intro r d hd _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    exact trace_surj e he
  · intro i a x y
    change tsign (d i) (a * (x + y)) = tsign (d i) (a * x) * tsign (d i) (a * y)
    rw [mul_add, sign_mul (d i) (hd i)]
  · intro i a b hab
    change (∑ x : GaloisField 2 (d i), tsign (d i) (x * (a + b))) = 0
    rw [sign_orth (d i) (hd i)]
    have hne : a + b ≠ 0 := by
      intro h
      exact hab ((gf_add_eq_zero_iff (d i) a b).mp h)
    simp [hne]
  · intro f
    exact crt_plancherel (fun i => GaloisField 2 (d i)) (fun i a x => tsign (d i) (a * x))
      (fun i a x y => by rw [mul_add, sign_mul (d i) (hd i)])
      (fun i a b => by rw [sign_orth (d i) (hd i)]; simp only [gf_add_eq_zero_iff])
      f

/-! ## Section E: task 4, the Moore determinant and the sharp permanent -/

/-! ## Task 4 helpers -/

/-- A product of powers of two is the power of the sum of the exponents. -/
private lemma prod_pow_two_pow {R : Type} [CommMonoid R] (x : R) (J : Finset ℕ) :
    ∏ j ∈ J, x ^ (2 ^ j) = x ^ (∑ j ∈ J, 2 ^ j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

/-- The sum of the first `s` powers of two. -/
private lemma sum_range_two_pow_eq (s : ℕ) : ∑ j ∈ Finset.range s, 2 ^ j = 2 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    omega

/-- The Frobenius power of a finite sum over the field with two elements. -/
private lemma pow_two_pow_sum {R : Type} [CommRing R] [CharP R 2] {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ S, f i) ^ (2 ^ m) = ∑ i ∈ S, (f i) ^ (2 ^ m) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

/-- The cube sum of a product supported on the image of a map vanishes unless the map is
surjective. -/
private lemma sum_eps_prod {R : Type} [CommRing R] [CharP R 2] {s : ℕ}
    (φ : Fin s → Fin s) (d : Fin s → R) :
    (∑ ε : Fin s → Bool, ∏ j : Fin s, (if ε (φ j) then d j else 0)) =
      if Function.Surjective φ then ∏ j : Fin s, d j else 0 := by
  set g : Fin s → Bool → R := fun i b =>
    ∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i), (if b then d j else 0)
  have hprod : ∀ ε : Fin s → Bool,
      ∏ j : Fin s, (if ε (φ j) then d j else 0) = ∏ i : Fin s, g i (ε i) := by
    intro ε
    have hf := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin s))) (g := φ) (fun j _ => Finset.mem_univ _)
      (fun j => if ε (φ j) then d j else 0)
    rw [← hf]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hsum : (∑ ε : Fin s → Bool, ∏ j : Fin s, (if ε (φ j) then d j else 0)) =
      ∏ i : Fin s, ∑ b : Bool, g i b := by
    simp_rw [hprod]
    exact (Fintype.prod_sum (fun i (b : Bool) => g i b)).symm
  rw [hsum]
  by_cases hsurj : Function.Surjective φ
  · simp only [hsurj, ↓reduceIte]
    have hfac : ∀ i : Fin s, (∑ b : Bool, g i b) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i), d j := by
      intro i
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, j₀ ∈ Finset.univ.filter (fun j : Fin s => φ j = i) := by
        obtain ⟨j, hj⟩ := hsurj i
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      simp only [g, Fintype.sum_bool]
      have hfalse : (∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i),
          (if false then d j else 0)) = 0 :=
        Finset.prod_eq_zero hj₀ (by simp)
      rw [hfalse, add_zero]
      refine Finset.prod_congr rfl fun j _ => by simp
    simp_rw [hfac]
    exact Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin s))) (g := φ) (fun j _ => Finset.mem_univ _) d
  · simp only [hsurj, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin s, i₀ ∉ Set.range φ := by
      by_contra hall
      exact hsurj (fun i => not_not.mp (not_exists.mp hall i))
    have hempty : Finset.univ.filter (fun j : Fin s => φ j = i₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ h
      exact hi₀ ⟨j, h⟩
    have hfac : (∑ b : Bool, g i₀ b) = 0 := by
      simp only [g, Fintype.sum_bool, hempty]
      simp [CharTwo.add_self_eq_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hfac

/-- The cube sum of a product supported on the image of a non-surjective map vanishes. -/
private lemma sum_eps_prod' {R : Type} [CommRing R] [CharP R 2] {s : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (φ : ι → Fin s) (d : ι → R) (hφ : ¬ Function.Surjective φ) :
    (∑ ε : Fin s → Bool, ∏ j : ι, (if ε (φ j) then d j else 0)) = 0 := by
  set g : Fin s → Bool → R := fun i b =>
    ∏ j ∈ Finset.univ.filter (fun j : ι => φ j = i), (if b then d j else 0)
  have hprod : ∀ ε : Fin s → Bool,
      ∏ j : ι, (if ε (φ j) then d j else 0) = ∏ i : Fin s, g i (ε i) := by
    intro ε
    have hf := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
      (t := (Finset.univ : Finset (Fin s))) (g := φ) (fun j _ => Finset.mem_univ _)
      (fun j => if ε (φ j) then d j else 0)
    rw [← hf]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hsum : (∑ ε : Fin s → Bool, ∏ j : ι, (if ε (φ j) then d j else 0)) =
      ∏ i : Fin s, ∑ b : Bool, g i b := by
    simp_rw [hprod]
    exact (Fintype.prod_sum (fun i (b : Bool) => g i b)).symm
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin s, i₀ ∉ Set.range φ := by
    by_contra hall
    exact hφ (fun i => not_not.mp (not_exists.mp hall i))
  have hempty : Finset.univ.filter (fun j : ι => φ j = i₀) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ h
    exact hi₀ ⟨j, h⟩
  have hfac : (∑ b : Bool, g i₀ b) = 0 := by
    simp only [g, Fintype.sum_bool, hempty]
    simp [CharTwo.add_self_eq_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) hfac

/-- The cube sum of a product of fewer than `s` linear forms vanishes. -/
private lemma sum_eps_linear_finset {R : Type} [CommRing R] [CharP R 2] {s : ℕ}
    (K : Finset (Fin s)) (c : Fin s → Fin s → R) (hK : K ≠ Finset.univ) :
    (∑ ε : Fin s → Bool, ∏ j ∈ K, (∑ i : Fin s, if ε i then c j i else 0)) = 0 := by
  have h1 : ∀ ε : Fin s → Bool,
      (∏ j ∈ K, (∑ i : Fin s, if ε i then c j i else 0)) =
        ∑ φ : K → Fin s, ∏ j : K, (if ε (φ j) then c j.1 (φ j) else 0) := by
    intro ε
    rw [← Finset.prod_coe_sort K]
    exact Fintype.prod_sum (fun (j : K) (i : Fin s) => if ε i then c j.1 i else 0)
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun φ _ => ?_
  refine sum_eps_prod' φ (fun j : K => c j.1 (φ j)) ?_
  intro hsurj
  have hle : Fintype.card (Fin s) ≤ Fintype.card K := Fintype.card_le_of_surjective _ hsurj
  have hlt : K.card < (Finset.univ : Finset (Fin s)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ K, hK⟩)
  rw [Fintype.card_coe, Fintype.card_fin] at hle
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  omega

/-- The shifted hypercube sum at the sharp degree `2 ^ s - 1` equals the permanent. -/
private lemma hypercube_perm_a {R : Type} [CommRing R] [CharP R 2] (s : ℕ) (a : R)
    (b : Fin s → R) :
    (∑ ε : Fin s → Bool, (a + ∑ i : Fin s, if ε i then b i else 0) ^ (2 ^ s - 1)) =
      ∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, b (σ j) ^ (2 ^ (j : ℕ)) := by
  set c : Fin s → Fin s → R := fun j i => (b i) ^ (2 ^ (j : ℕ))
  set A : Fin s → R := fun j => a ^ (2 ^ (j : ℕ))
  set L : (Fin s → Bool) → Fin s → R := fun ε j => ∑ i : Fin s, if ε i then c j i else 0
  have hstep : ∀ ε : Fin s → Bool,
      (a + ∑ i : Fin s, if ε i then b i else 0) ^ (2 ^ s - 1) =
        ∏ j : Fin s, (A j + L ε j) := by
    intro ε
    set y : R := ∑ i : Fin s, if ε i then b i else 0
    have hbits : (a + y) ^ (2 ^ s - 1) = ∏ j ∈ Finset.range s, (a + y) ^ (2 ^ j) := by
      rw [← sum_range_two_pow_eq s, ← prod_pow_two_pow]
    rw [hbits, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [add_pow_char_pow]
    congr 1
    have hsum : y ^ (2 ^ (j : ℕ)) = ∑ i : Fin s, if ε i then c j i else 0 := by
      rw [pow_two_pow_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [c]
    exact hsum
  simp_rw [hstep]
  have hexp : ∀ ε : Fin s → Bool,
      (∏ j : Fin s, (A j + L ε j)) =
        ∑ J ∈ (Finset.univ : Finset (Fin s)).powerset,
          (∏ j ∈ J, A j) * (∏ j ∈ Finset.univ \ J, L ε j) :=
    fun ε => Finset.prod_add A (L ε) Finset.univ
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (∅ : Finset (Fin s))]
  · simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
    have hexp2 : ∀ ε : Fin s → Bool, (∏ j ∈ (Finset.univ : Finset (Fin s)), L ε j) =
        ∑ φ : Fin s → Fin s, ∏ j : Fin s, (if ε (φ j) then c j (φ j) else 0) :=
      fun ε => Fintype.prod_sum (fun j (i : Fin s) => if ε i then c j i else 0)
    simp_rw [hexp2]
    rw [Finset.sum_comm]
    simp_rw [sum_eps_prod]
    rw [← Finset.sum_filter]
    have hfin : (∑ φ ∈ Finset.univ.filter (fun φ : Fin s → Fin s => Function.Surjective φ),
        ∏ j : Fin s, c j (φ j)) = ∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, c j (σ j) := by
      symm
      refine Finset.sum_bij (fun σ _ => (σ : Fin s → Fin s)) ?_ ?_ ?_ ?_
      · intro σ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
      · intro σ₁ _ σ₂ _ h
        exact Equiv.ext (congr_fun h)
      · intro φ hφ
        have hsurj : Function.Surjective φ := (Finset.mem_filter.mp hφ).2
        have hinj : Function.Injective φ := (Finite.injective_iff_surjective).mpr hsurj
        exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, Finset.mem_univ _, rfl⟩
      · intro σ _
        rfl
    rw [hfin]
  · intro J _ hJ
    have hne : Finset.univ \ J ≠ Finset.univ := by
      intro h
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
      have hx' : x ∈ Finset.univ \ J := by
        rw [h]
        exact Finset.mem_univ x
      exact (Finset.mem_sdiff.mp hx').2 hx
    have hzero : (∑ ε : Fin s → Bool, ∏ j ∈ Finset.univ \ J, L ε j) = 0 :=
      sum_eps_linear_finset (Finset.univ \ J) c hne
    rw [← Finset.mul_sum, hzero, mul_zero]
  · intro h
    exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h

/-- The sum over `Fin 2 → Bool` is the sum over the four explicit Boolean vectors. -/
private lemma sum_fin2_bool {R : Type*} [AddCommMonoid R] (f : (Fin 2 → Bool) → R) :
    (∑ ε : Fin 2 → Bool, f ε) =
      f (fun _ => false) + f (fun i => decide (i = 0)) + f (fun i => decide (i = 1)) +
        f (fun _ => true) := by
  have h : (∑ ε : Fin 2 → Bool, f ε) =
      ∑ p : Bool × Bool, f ((piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm p) := by
    exact (Fintype.sum_equiv (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm _ _
      (fun _ => rfl)).symm
  rw [h, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have e1 : (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm (false, false) = fun _ => false := by
    decide
  have e2 : (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm (true, false) =
      fun i => decide (i = 0) := by decide
  have e3 : (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm (false, true) =
      fun i => decide (i = 1) := by decide
  have e4 : (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm (true, true) = fun _ => true := by
    decide
  rw [e1, e2, e3, e4]
  abel

/-- The sum over `Fin 3 → Bool` is the sum over the eight explicit Boolean vectors. -/
private lemma sum_fin3_bool {R : Type*} [AddCommMonoid R] (f : (Fin 3 → Bool) → R) :
    (∑ ε : Fin 3 → Bool, f ε) =
      f (fun _ => false) + f (fun i => decide (i = 0)) + f (fun i => decide (i = 1)) +
        f (fun i => decide (i = 2)) + f (fun i => decide (i = 0) || decide (i = 1)) +
        f (fun i => decide (i = 0) || decide (i = 2)) +
        f (fun i => decide (i = 1) || decide (i = 2)) + f (fun _ => true) := by
  have h : (∑ ε : Fin 3 → Bool, f ε) =
      ∑ p : Bool × (Fin 2 → Bool), f (Fin.cons p.1 p.2) := by
    exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 3 => Bool)) _ _ (fun _ => rfl)).symm
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [sum_fin2_bool]
  have c1 : Fin.cons false (fun _ : Fin 2 => false) = fun _ => false := by decide
  have c2 : Fin.cons false (fun i : Fin 2 => decide (i = 0)) = fun i => decide (i = 1) := by
    decide
  have c3 : Fin.cons false (fun i : Fin 2 => decide (i = 1)) = fun i => decide (i = 2) := by
    decide
  have c4 : Fin.cons false (fun _ : Fin 2 => true) =
      fun i => decide (i = 1) || decide (i = 2) := by decide
  have c5 : Fin.cons true (fun _ : Fin 2 => false) = fun i => decide (i = 0) := by decide
  have c6 : Fin.cons true (fun i : Fin 2 => decide (i = 0)) =
      fun i => decide (i = 0) || decide (i = 1) := by decide
  have c7 : Fin.cons true (fun i : Fin 2 => decide (i = 1)) =
      fun i => decide (i = 0) || decide (i = 2) := by decide
  have c8 : Fin.cons true (fun _ : Fin 2 => true) = fun _ => true := by decide
  rw [c1, c2, c3, c4, c5, c6, c7, c8]
  abel

/-- Twice any element vanishes in characteristic two. -/
private lemma two_mul_eq_zero {R : Type} [CommRing R] [CharP R 2] (x : R) : 2 * x = 0 := by
  have h : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [h, zero_mul]

/-- The two-variable hypercube sum at the sharp degree is the product of the three nonzero
linear forms. -/
private lemma hypercube2_eq {R : Type} [CommRing R] [CharP R 2] (b : Fin 2 → R) :
    (∑ ε : Fin 2 → Bool, (∑ i : Fin 2, if ε i then b i else 0) ^ 3) =
      b 0 * b 1 * (b 0 + b 1) := by
  rw [sum_fin2_bool]
  simp [Fin.sum_univ_two]
  calc b 0 ^ 3 + b 1 ^ 3 + (b 0 + b 1) ^ 3
      = b 0 * b 1 * (b 0 + b 1) +
          2 * (b 1 ^ 3 + b 0 * b 1 ^ 2 + b 0 ^ 2 * b 1 + b 0 ^ 3) := by ring
    _ = b 0 * b 1 * (b 0 + b 1) := by rw [two_mul_eq_zero, add_zero]

/-- The three-variable hypercube sum at the sharp degree is the product of the seven nonzero
linear forms. -/
private lemma hypercube3_eq {R : Type} [CommRing R] [CharP R 2] (b : Fin 3 → R) :
    (∑ ε : Fin 3 → Bool, (∑ i : Fin 3, if ε i then b i else 0) ^ 7) =
      b 0 * b 1 * b 2 * (b 0 + b 1) * (b 0 + b 2) * (b 1 + b 2) * (b 0 + b 1 + b 2) := by
  rw [sum_fin3_bool]
  simp [Fin.sum_univ_three]
  calc b 0 ^ 7 + b 1 ^ 7 + b 2 ^ 7 + (b 0 + b 1) ^ 7 + (b 0 + b 2) ^ 7 +
        (b 1 + b 2) ^ 7 + (b 0 + b 1 + b 2) ^ 7
      = b 0 * b 1 * b 2 * (b 0 + b 1) * (b 0 + b 2) * (b 1 + b 2) * (b 0 + b 1 + b 2) + 2 *
          (2 * b 2 ^ 7 + 7 * b 1 * b 2 ^ 6 + 21 * b 1 ^ 2 * b 2 ^ 5
        + 35 * b 1 ^ 3 * b 2 ^ 4 + 35 * b 1 ^ 4 * b 2 ^ 3 + 21 * b 1 ^ 5 * b 2 ^ 2
        + 7 * b 1 ^ 6 * b 2 + 2 * b 1 ^ 7 + 7 * b 0 * b 2 ^ 6
        + 21 * b 0 * b 1 * b 2 ^ 5 + 52 * b 0 * b 1 ^ 2 * b 2 ^ 4 +
          69 * b 0 * b 1 ^ 3 * b 2 ^ 3
        + 52 * b 0 * b 1 ^ 4 * b 2 ^ 2 + 21 * b 0 * b 1 ^ 5 * b 2 + 7 * b 0 * b 1 ^ 6
        + 21 * b 0 ^ 2 * b 2 ^ 5 + 52 * b 0 ^ 2 * b 1 * b 2 ^ 4 +
          103 * b 0 ^ 2 * b 1 ^ 2 * b 2 ^ 3
        + 103 * b 0 ^ 2 * b 1 ^ 3 * b 2 ^ 2 + 52 * b 0 ^ 2 * b 1 ^ 4 * b 2 +
          21 * b 0 ^ 2 * b 1 ^ 5
        + 35 * b 0 ^ 3 * b 2 ^ 4 + 69 * b 0 ^ 3 * b 1 * b 2 ^ 3 +
          103 * b 0 ^ 3 * b 1 ^ 2 * b 2 ^ 2
        + 69 * b 0 ^ 3 * b 1 ^ 3 * b 2 + 35 * b 0 ^ 3 * b 1 ^ 4 + 35 * b 0 ^ 4 * b 2 ^ 3
        + 52 * b 0 ^ 4 * b 1 * b 2 ^ 2 + 52 * b 0 ^ 4 * b 1 ^ 2 * b 2 + 35 * b 0 ^ 4 * b 1 ^ 3
        + 21 * b 0 ^ 5 * b 2 ^ 2 + 21 * b 0 ^ 5 * b 1 * b 2 + 21 * b 0 ^ 5 * b 1 ^ 2
        + 7 * b 0 ^ 6 * b 2 + 7 * b 0 ^ 6 * b 1 + 2 * b 0 ^ 7) := by ring
    _ = b 0 * b 1 * b 2 * (b 0 + b 1) * (b 0 + b 2) * (b 1 + b 2) * (b 0 + b 1 + b 2) := by
      rw [two_mul_eq_zero, add_zero]

theorem F2tMooreDetSharpPerm :
    (∀ (s : ℕ), 1 ≤ s → ∀ (R : Type) [CommRing R] [CharP R 2] (a : R) (b : Fin s → R),
      ∑ ε : Fin s → Bool, (a + ∑ i : Fin s, if ε i then b i else 0) ^ (2 ^ s - 1) =
        ∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, b (σ j) ^ (2 ^ (j : ℕ))) ∧
    (∀ (R : Type) [CommRing R] [CharP R 2] (a : R) (b : Fin 2 → R),
      ∑ ε : Fin 2 → Bool, (a + ∑ i : Fin 2, if ε i then b i else 0) ^ 3 =
        b 0 * b 1 * (b 0 + b 1)) ∧
    (∀ (R : Type) [CommRing R] [CharP R 2] (a : R) (b : Fin 3 → R),
      ∑ ε : Fin 3 → Bool, (a + ∑ i : Fin 3, if ε i then b i else 0) ^ 7 =
        b 0 * b 1 * b 2 * (b 0 + b 1) * (b 0 + b 2) * (b 1 + b 2) * (b 0 + b 1 + b 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s _ R _ _ a b
    exact hypercube_perm_a s a b
  · intro R _ _ a b
    have h1 : (∑ ε : Fin 2 → Bool, (a + ∑ i : Fin 2, if ε i then b i else 0) ^ 3) =
        ∑ σ : Equiv.Perm (Fin 2), ∏ j : Fin 2, b (σ j) ^ (2 ^ (j : ℕ)) := by
      simpa using hypercube_perm_a 2 a b
    have h2 : (∑ ε : Fin 2 → Bool, (∑ i : Fin 2, if ε i then b i else 0) ^ 3) =
        ∑ σ : Equiv.Perm (Fin 2), ∏ j : Fin 2, b (σ j) ^ (2 ^ (j : ℕ)) := by
      simpa using hypercube_perm_a 2 (0 : R) b
    rw [h1, ← h2, hypercube2_eq b]
  · intro R _ _ a b
    have h1 : (∑ ε : Fin 3 → Bool, (a + ∑ i : Fin 3, if ε i then b i else 0) ^ 7) =
        ∑ σ : Equiv.Perm (Fin 3), ∏ j : Fin 3, b (σ j) ^ (2 ^ (j : ℕ)) := by
      simpa using hypercube_perm_a 3 a b
    have h2 : (∑ ε : Fin 3 → Bool, (∑ i : Fin 3, if ε i then b i else 0) ^ 7) =
        ∑ σ : Equiv.Perm (Fin 3), ∏ j : Fin 3, b (σ j) ^ (2 ^ (j : ℕ)) := by
      simpa using hypercube_perm_a 3 (0 : R) b
    rw [h1, ← h2, hypercube3_eq b]

/-! ## Section F: task 5, the Gowers box-norm Cauchy-Schwarz -/

/-! ## Task 5 helpers -/

/-- Boolean selection of a group element. -/
private def bsel {α : Type*} [Zero α] (b : Bool) (x : α) : α := if b then x else 0

/-- Splitting a `Fin (n+1)` sum along the last coordinate. -/
private lemma snoc_sum (t n : ℕ) (e : Fin t → ZMod 2) (h' : Fin n → (Fin t → ZMod 2))
    (ω' : Fin n → Bool) (b : Bool) :
    (∑ i : Fin (n + 1),
      bsel (Fin.snoc (α := fun _ => Bool) ω' b i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)) =
      (∑ i : Fin n, bsel (ω' i) (h' i)) + bsel b e := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The box product over `Fin (n+1)` shifts is the product of the two half-box products. -/
private lemma box_snoc (t n : ℕ) (f : (Fin t → ZMod 2) → ℝ) (x e : Fin t → ZMod 2)
    (h' : Fin n → (Fin t → ZMod 2)) :
    (∏ ω : Fin (n + 1) → Bool,
      f (x + ∑ i : Fin (n + 1), bsel (ω i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i))) =
    (∏ ω' : Fin n → Bool, f (x + e + ∑ i : Fin n, bsel (ω' i) (h' i))) *
      (∏ ω' : Fin n → Bool, f (x + ∑ i : Fin n, bsel (ω' i) (h' i))) := by
  have h1 : (∏ ω : Fin (n + 1) → Bool,
      f (x + ∑ i : Fin (n + 1), bsel (ω i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i))) =
      ∏ q : Bool × (Fin n → Bool),
        f (x + ∑ i : Fin (n + 1),
          bsel (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool) q i)
            (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)) :=
    (Fintype.prod_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool))
      (fun q => f (x + ∑ i : Fin (n + 1),
        bsel (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool) q i)
          (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)))
      (fun ω => f (x + ∑ i : Fin (n + 1),
        bsel (ω i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)))
      (fun _ => rfl)).symm
  rw [h1, Fintype.prod_prod_type]
  simp_rw [Fin.snocEquiv_apply]
  simp_rw [snoc_sum]
  rw [Fintype.prod_bool]
  simp only [bsel, ↓reduceIte, Bool.false_eq_true, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun ω' _ => ?_
  congr 1
  ring

/-- The box-norm doubling identity: the order `n + 1` box sum is the sum of squares of the
order `n` box correlations. -/
private lemma box_doubling (t n : ℕ) (f : (Fin t → ZMod 2) → ℝ) :
    (∑ x : Fin t → ZMod 2, ∑ h : Fin (n + 1) → (Fin t → ZMod 2),
      ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0)) =
    ∑ h : Fin n → (Fin t → ZMod 2),
      (∑ x : Fin t → ZMod 2, ∏ ω : Fin n → Bool, f (x + ∑ i : Fin n, if ω i then h i else 0)) ^ 2 := by
  set g : (Fin n → (Fin t → ZMod 2)) → (Fin t → ZMod 2) → ℝ := fun h' y =>
    ∏ ω' : Fin n → Bool, f (y + ∑ i : Fin n, bsel (ω' i) (h' i))
  have hinner : ∀ x : Fin t → ZMod 2,
      (∑ h : Fin (n + 1) → (Fin t → ZMod 2),
        ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0)) =
      ∑ h' : Fin n → (Fin t → ZMod 2), ∑ e : Fin t → ZMod 2, g h' x * g h' (x + e) := by
    intro x
    change (∑ h : Fin (n + 1) → (Fin t → ZMod 2),
        ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), bsel (ω i) (h i))) = _
    have h1 : (∑ h : Fin (n + 1) → (Fin t → ZMod 2),
        ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), bsel (ω i) (h i))) =
        ∑ q : (Fin t → ZMod 2) × (Fin n → (Fin t → ZMod 2)),
          ∏ ω : Fin (n + 1) → Bool,
            f (x + ∑ i : Fin (n + 1),
              bsel (ω i) (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin t → ZMod 2) q i)) :=
      (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin t → ZMod 2))
        (fun q => ∏ ω : Fin (n + 1) → Bool,
          f (x + ∑ i : Fin (n + 1),
            bsel (ω i) (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin t → ZMod 2) q i)))
        (fun h => ∏ ω : Fin (n + 1) → Bool,
          f (x + ∑ i : Fin (n + 1), bsel (ω i) (h i)))
        (fun _ => rfl)).symm
    rw [h1, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h' _ => ?_
    have h2 : (∏ ω : Fin (n + 1) → Bool,
        f (x + ∑ i : Fin (n + 1),
          bsel (ω i) (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin t → ZMod 2) (e, h') i))) =
        ∏ ω : Fin (n + 1) → Bool,
          f (x + ∑ i : Fin (n + 1),
            bsel (ω i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)) := rfl
    rw [h2]
    rw [box_snoc t n f x e h', mul_comm]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  have h2 : (∑ x : Fin t → ZMod 2, ∑ e : Fin t → ZMod 2, g h' x * g h' (x + e)) =
      ∑ x : Fin t → ZMod 2, g h' x * ∑ y : Fin t → ZMod 2, g h' y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ => x + e) ?_ ?_ ?_ ?_
    · intro e _; exact Finset.mem_univ _
    · intro e₁ _ e₂ _ h; exact add_left_cancel h
    · intro y _; refine ⟨y - x, Finset.mem_univ _, by ring⟩
    · intro e _; rfl
  rw [h2]
  have h3 : (∑ x : Fin t → ZMod 2, g h' x * ∑ y : Fin t → ZMod 2, g h' y) =
      (∑ x : Fin t → ZMod 2, g h' x) ^ 2 := by
    rw [sq, Finset.sum_mul]
  rw [h3]
  rfl

/-- The product over `Fin 2 → Bool` is the product over the four explicit Boolean vectors. -/
private lemma prod_fin2_bool {R : Type*} [CommMonoid R] (g : (Fin 2 → Bool) → R) :
    (∏ ε : Fin 2 → Bool, g ε) =
      g (fun _ => false) * g (fun i => decide (i = 0)) * g (fun i => decide (i = 1)) *
        g (fun _ => true) := by
  have h : (∏ ε : Fin 2 → Bool, g ε) =
      ∏ p : Bool × Bool, g ((piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm p) := by
    exact (Fintype.prod_equiv (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm _ _
      (fun _ => rfl)).symm
  rw [h, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  have e1 : (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm (false, false) = fun _ => false := by
    decide
  have e2 : (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm (true, false) =
      fun i => decide (i = 0) := by decide
  have e3 : (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm (false, true) =
      fun i => decide (i = 1) := by decide
  have e4 : (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm (true, true) = fun _ => true := by
    decide
  rw [e1, e2, e3, e4]
  ac_rfl

/-- The explicit two-shift box product. -/
private lemma box2_explicit (t : ℕ) (f : (Fin t → ZMod 2) → ℝ) (x : Fin t → ZMod 2)
    (h : Fin 2 → (Fin t → ZMod 2)) :
    (∏ ω : Fin 2 → Bool, f (x + ∑ i : Fin 2, if ω i then h i else 0)) =
      f x * f (x + h 0) * f (x + h 1) * f (x + h 0 + h 1) := by
  have e0 : (∑ i : Fin 2, if (fun _ : Fin 2 => false) i then h i else 0) = 0 := by simp
  have e1 : (∑ i : Fin 2, if (fun i : Fin 2 => decide (i = 0)) i then h i else 0) = h 0 := by
    simp
  have e2 : (∑ i : Fin 2, if (fun i : Fin 2 => decide (i = 1)) i then h i else 0) = h 1 := by
    simp
  have e3 : (∑ i : Fin 2, if (fun _ : Fin 2 => true) i then h i else 0) = h 0 + h 1 := by
    simp [Fin.sum_univ_two]
  rw [prod_fin2_bool, e0, e1, e2, e3]
  simp only [add_zero, add_assoc]

theorem F2tGowersU2LeU3Cauchy :
    (∀ (t : ℕ) (f : (Fin t → ZMod 2) → ℝ) (x : Fin t → ZMod 2)
      (h : Fin 2 → (Fin t → ZMod 2)),
      (∏ ω : Fin 2 → Bool, f (x + ∑ i : Fin 2, if ω i then h i else 0)) =
        f x * f (x + h 0) * f (x + h 1) * f (x + h 0 + h 1)) ∧
    (∀ (t : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      (∑ x : Fin t → ZMod 2, ∑ h : Fin 2 → (Fin t → ZMod 2),
        ∏ ω : Fin 2 → Bool, f (x + ∑ i : Fin 2, if ω i then h i else 0)) ^ 2 ≤
      (2 : ℝ) ^ (2 * t) *
        ∑ x : Fin t → ZMod 2, ∑ h : Fin 3 → (Fin t → ZMod 2),
          ∏ ω : Fin 3 → Bool, f (x + ∑ i : Fin 3, if ω i then h i else 0)) ∧
    (∀ (t n : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      (∑ x : Fin t → ZMod 2, ∑ h : Fin n → (Fin t → ZMod 2),
        ∏ ω : Fin n → Bool, f (x + ∑ i : Fin n, if ω i then h i else 0)) ^ 2 ≤
      (2 : ℝ) ^ (t * n) *
        ∑ x : Fin t → ZMod 2, ∑ h : Fin (n + 1) → (Fin t → ZMod 2),
          ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0)) := by
  have hgen : ∀ (t n : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      (∑ x : Fin t → ZMod 2, ∑ h : Fin n → (Fin t → ZMod 2),
        ∏ ω : Fin n → Bool, f (x + ∑ i : Fin n, if ω i then h i else 0)) ^ 2 ≤
      (2 : ℝ) ^ (t * n) *
        ∑ x : Fin t → ZMod 2, ∑ h : Fin (n + 1) → (Fin t → ZMod 2),
          ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0) := by
    intro t n f
    set B : (Fin n → (Fin t → ZMod 2)) → ℝ := fun h =>
      ∑ x : Fin t → ZMod 2, ∏ ω : Fin n → Bool, f (x + ∑ i : Fin n, if ω i then h i else 0)
    have hS : (∑ x : Fin t → ZMod 2, ∑ h : Fin n → (Fin t → ZMod 2),
        ∏ ω : Fin n → Bool, f (x + ∑ i : Fin n, if ω i then h i else 0)) = ∑ h, B h :=
      Finset.sum_comm
    have hD : (∑ x : Fin t → ZMod 2, ∑ h : Fin (n + 1) → (Fin t → ZMod 2),
        ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0)) =
        ∑ h, (B h) ^ 2 := box_doubling t n f
    rw [hS, hD]
    have hcs : (∑ h, B h * (1 : ℝ)) ^ 2 ≤ (∑ h, (B h) ^ 2) * (∑ _h, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ B (fun _ => (1 : ℝ))
    have hcard : (∑ _h : Fin n → (Fin t → ZMod 2), (1 : ℝ) ^ 2) = (2 : ℝ) ^ (t * n) := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
      push_cast
      rw [← pow_mul]
    simp only [mul_one] at hcs
    rw [hcard] at hcs
    linarith
  refine ⟨?_, ?_, hgen⟩
  · intro t f x h
    exact box2_explicit t f x h
  · intro t f
    have hgen2 := hgen t 2 f
    have h2t : (2 : ℝ) ^ (t * 2) = (2 : ℝ) ^ (2 * t) := by
      rw [mul_comm]
    rw [h2t] at hgen2
    exact hgen2

/-! ## Section G: task 6, the Frobenius squarefree shift law -/

/-! ## Task 6 helpers -/

/-- The derivative of a square vanishes over the field with two elements. -/
private lemma deriv_sq_eq_zero (p : Polynomial (ZMod 2)) :
    Polynomial.derivative (p ^ 2) = 0 := by
  rw [Polynomial.derivative_sq]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, map_zero]
  simp

/-- The derivative of the Frobenius shift `F ^ 2 + X` is one. -/
private lemma deriv_sq_add_X (F : Polynomial (ZMod 2)) :
    Polynomial.derivative (F ^ 2 + Polynomial.X) = 1 := by
  rw [Polynomial.derivative_add, deriv_sq_eq_zero, Polynomial.derivative_X, zero_add]

/-- The Frobenius shift `F ^ 2 + X` is always squarefree. -/
private lemma squarefree_sq_add_X (F : Polynomial (ZMod 2)) :
    Squarefree (F ^ 2 + Polynomial.X) := by
  intro p hp
  obtain ⟨r, hr⟩ := hp
  have hd : Polynomial.derivative (F ^ 2 + Polynomial.X) = p ^ 2 * Polynomial.derivative r := by
    have h1 : F ^ 2 + Polynomial.X = p ^ 2 * r := by rw [hr, sq]
    rw [h1, Polynomial.derivative_mul, deriv_sq_eq_zero, zero_mul, zero_add]
  rw [deriv_sq_add_X] at hd
  have hdvd : p ∣ (1 : Polynomial (ZMod 2)) := ⟨p * Polynomial.derivative r, by
    calc (1 : Polynomial (ZMod 2)) = p ^ 2 * Polynomial.derivative r := hd
      _ = p * (p * Polynomial.derivative r) := by ring⟩
  exact isUnit_of_dvd_one hdvd

/-- The Frobenius shift doubles the degree of a non-zero polynomial. -/
private lemma natDegree_sq_add_X (F : Polynomial (ZMod 2)) (hF : 1 ≤ F.natDegree) :
    (F ^ 2 + Polynomial.X).natDegree = 2 * F.natDegree := by
  have hF0 : F ≠ 0 := by
    intro h0
    have hd : F.natDegree = 0 := by simp [h0]
    omega
  have hlc : F.leadingCoeff ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hF0)
  have hsq : (F ^ 2).natDegree = 2 * F.natDegree := Polynomial.natDegree_pow' hlc
  have hlt : (Polynomial.X : Polynomial (ZMod 2)).natDegree < (F ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hsq]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hsq]

/-- The Frobenius shift is injective. -/
private lemma sq_add_X_injective (F G : Polynomial (ZMod 2))
    (h : F ^ 2 + Polynomial.X = G ^ 2 + Polynomial.X) : F = G := by
  have h2 : F ^ 2 = G ^ 2 := add_right_cancel h
  have h3 : (F + G) ^ 2 = 0 := by
    have hp : (F + G) ^ (2 ^ 1) = F ^ (2 ^ 1) + G ^ (2 ^ 1) := add_pow_char_pow F G 2 1
    simp only [Nat.pow_one] at hp
    rw [hp, h2, CharTwo.add_self_eq_zero]
  have h4 : F + G = 0 := sq_eq_zero_iff.mp h3
  calc F = F + 0 := (add_zero F).symm
    _ = F + (F + G) := by rw [h4]
    _ = (F + F) + G := by ring
    _ = 0 + G := by rw [CharTwo.add_self_eq_zero F]
    _ = G := zero_add G

/-- The Moebius function of a squarefree polynomial squares to one. -/
private lemma moebius_sq_of_squarefree {F : Polynomial (ZMod 2)} (h : Squarefree F) :
    (UniqueFactorizationMonoid.moebius F) ^ 2 = 1 := by
  rw [h.moebius_eq, ← pow_mul]
  norm_num

theorem F2tFrobeniusSquarefreeShift :
    (∀ (F : Polynomial (ZMod 2)),
      Polynomial.derivative (F ^ 2 + Polynomial.X) = 1) ∧
    (∀ (F : Polynomial (ZMod 2)), Squarefree (F ^ 2 + Polynomial.X)) ∧
    (∀ (F : Polynomial (ZMod 2)), 1 ≤ F.natDegree →
      (F ^ 2 + Polynomial.X).natDegree = 2 * F.natDegree) ∧
    (∀ (F G : Polynomial (ZMod 2)), F ^ 2 + Polynomial.X = G ^ 2 + Polynomial.X → F = G) ∧
    (∀ (F : Polynomial (ZMod 2)),
      (UniqueFactorizationMonoid.moebius (F ^ 2 + Polynomial.X)) ^ 2 = 1) := by
  refine ⟨deriv_sq_add_X, squarefree_sq_add_X, natDegree_sq_add_X, sq_add_X_injective, ?_⟩
  intro F
  exact moebius_sq_of_squarefree (squarefree_sq_add_X F)

end Conjectures.Goldbach
