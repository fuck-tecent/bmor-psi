import Mathlib

/-
Independent proof of a statement motivated by Visio-Vanitas and collaborators.
Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9/1+a/OnePlusA/Sieve/FinitePartition.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabUnbalancedPartition :
    (by
  classical
  exact
    ∀ (N : ℕ) (P : Finset ℕ) (a z x : ℝ), 1 < a → 1 ≤ z →
      let S := P.filter (fun p => p.Prime ∧ 2 ≤ N-p)
      let C := S.filter (fun p => (N-p).primeFactorsList.length ≤ 2)
      let G := S.filter (fun p => ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧
        N-p = r*q ∧ (r : ℝ) ≤ (q : ℝ) ^ (a-1))
      let bad := fun p : ℕ => ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-p = r*q ∧
        z ≤ (r : ℝ) ∧ (q : ℝ) ^ (a-1) < (r : ℝ) ∧ (r*q).Coprime N
      let H := S.filter (fun p => bad p ∧ (p : ℝ) < x)
      let J := S.filter (fun p => bad p ∧ x ≤ (p : ℝ))
      C.card ≤ G.card + H.card + J.card + N.sqrt +
        ⌊z ^ (1 + 1/(a-1))⌋₊ + N.primeFactors.card) := by
  classical
  intro N P a z x ha hz S C G bad H J
  let B : ℕ := ⌊z ^ (1 + 1/(a-1))⌋₊
  let Q := (Finset.Icc 1 N.sqrt).image (fun q => N-q*q)
  let L := (Finset.Icc 1 B).image (fun m => N-m)
  have hQ : Q.card ≤ N.sqrt := by
    calc
      Q.card ≤ (Finset.Icc 1 N.sqrt).card := Finset.card_image_le
      _ = _ := by simp
  have hL : L.card ≤ B := by
    calc
      L.card ≤ (Finset.Icc 1 B).card := Finset.card_image_le
      _ = _ := by simp
  have ha1 : 0 < a-1 := sub_pos.mpr ha
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hCover : C ⊆ ((G ∪ H) ∪ J) ∪ ((Q ∪ L) ∪ N.primeFactors) := by
    intro p hp
    obtain ⟨hpS, hLen⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hPrime, hDiff⟩ := Finset.mem_filter.mp hpS
    have hMul : (N-p).primeFactorsList.prod = N-p := Nat.prod_primeFactorsList (by omega)
    have hFactor : ∀ q ∈ (N-p).primeFactorsList, Nat.Prime q :=
      fun _ h => Nat.prime_of_mem_primeFactorsList h
    have hCases : (N-p).Prime ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-p = r*q := by
      cases hFactors : (N-p).primeFactorsList with
      | nil =>
        simp [hFactors] at hMul
        omega
      | cons r rs =>
        have hr := hFactor r (by rw [hFactors]; simp)
        cases rs with
        | nil =>
          have hEq : r = N-p := by simpa [hFactors] using hMul
          exact Or.inl (hEq ▸ hr)
        | cons q qs =>
          have hq := hFactor q (by rw [hFactors]; simp)
          have hqs : qs = [] := by
            apply List.eq_nil_of_length_eq_zero
            rw [hFactors] at hLen
            simp only [List.length_cons] at hLen
            omega
          subst qs
          have hEq : N-p = r*q := by simpa [hFactors] using hMul.symm
          rcases le_total r q with h | h
          · exact Or.inr ⟨r,q,hr,hq,h,hEq⟩
          · exact Or.inr ⟨q,r,hq,hr,h,mul_comm r q ▸ hEq⟩
    simp only [Finset.mem_union]
    rcases hCases with hm | ⟨r,q,hr,hq,hrq,hm⟩
    · refine Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hpS,1,N-p,Or.inl rfl,hm,by simp,?_⟩)))
      apply Real.one_le_rpow
      · exact_mod_cast hm.one_le
      · exact ha1.le
    by_cases hGood : (r : ℝ) ≤ (q : ℝ) ^ (a-1)
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hpS,r,q,Or.inr hr,hq,hm,hGood⟩)))
    by_cases hSame : r = q
    · subst q
      have hrN : r ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
      have hImage : p ∈ Q := Finset.mem_image.mpr
        ⟨r,Finset.mem_Icc.mpr ⟨hr.one_le,hrN⟩,by omega⟩
      exact Or.inr (Or.inl (Or.inl hImage))
    have hStrict : (q : ℝ) ^ (a-1) < (r : ℝ) := lt_of_not_ge hGood
    by_cases hSmall : (r : ℝ) < z
    · have hqBound : (q : ℝ) < z ^ (1/(a-1)) := by
        have h := Real.rpow_lt_rpow (by positivity : 0 ≤ (q : ℝ) ^ (a-1))
          (hStrict.trans hSmall) (one_div_pos.mpr ha1)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel ha1.ne', Real.rpow_one] at h
      have hProd : ((N-p : ℕ) : ℝ) ≤ z ^ (1 + 1/(a-1)) := by
        rw [hm, Nat.cast_mul, Real.rpow_add hz0, Real.rpow_one]
        exact mul_le_mul hSmall.le hqBound.le (by positivity) hz0.le
      have hImage : p ∈ L := Finset.mem_image.mpr
        ⟨N-p,Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor hProd⟩,by omega⟩
      exact Or.inr (Or.inl (Or.inr hImage))
    by_cases hUnit : (r*q).Coprime N
    · have hBad : bad p :=
        ⟨r,q,hr,hq,lt_of_le_of_ne hrq hSame,hm,le_of_not_gt hSmall,hStrict,hUnit⟩
      rcases lt_or_ge (p : ℝ) x with hLeft | hRight
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpS,hBad,hLeft⟩)))
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpS,hBad,hRight⟩))
    · obtain ⟨d,hd,hdrq,hdN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hUnit
      have hdShift : d ∣ N-p := hm ▸ hdrq
      have hdp : d ∣ p := by
        have hh := Nat.dvd_sub hdN hdShift
        have he : N-(N-p) = p := by omega
        rwa [he] at hh
      have hEq : d = p := ((Nat.dvd_prime hPrime).mp hdp).resolve_left hd.ne_one
      exact Or.inr (Or.inr (Nat.mem_primeFactors.mpr ⟨hPrime,hEq ▸ hdN,by omega⟩))
  have hTargets : ((G ∪ H) ∪ J).card ≤ G.card + H.card + J.card := by
    have h := Finset.card_union_le (G ∪ H) J
    have h' := Finset.card_union_le G H
    omega
  have hErrors : ((Q ∪ L) ∪ N.primeFactors).card ≤ N.sqrt + B + N.primeFactors.card := by
    have h := Finset.card_union_le (Q ∪ L) N.primeFactors
    have h' := Finset.card_union_le Q L
    omega
  have hSum := (Finset.card_le_card hCover).trans
    (Finset.card_union_le ((G ∪ H) ∪ J) ((Q ∪ L) ∪ N.primeFactors))
  change C.card ≤ G.card + H.card + J.card + N.sqrt + B + N.primeFactors.card
  omega
