import Mathlib
import Conjectures.Goldbach.AntOkNormTwoQuotientZmodTwo
import Conjectures.Goldbach.AntOkResidueUnitSumIffNormNeTwo

private theorem norm_two_residue {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (hP : P.absNorm = 2) :
    (1 : NumberField.RingOfIntegers K ⧸ P) + 1 = 0 ∧
      ∀ x : NumberField.RingOfIntegers K ⧸ P, x ≠ 0 → x = 1 := by
  obtain ⟨e⟩ := Conjectures.Goldbach.AntOkNormTwoQuotientZmodTwo K P hP
  constructor
  · apply e.injective
    rw [map_add, map_one, map_zero]
    decide
  · intro x hx
    have hx' : e x ≠ 0 := by
      intro h
      exact hx (e.injective (h.trans e.map_zero.symm))
    have hv : (e x).val ≠ 0 := by
      intro h
      exact hx' (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
    apply e.injective
    rw [map_one]
    apply ZMod.val_injective 2
    rw [ZMod.val_one'' (by decide : (2 : ℕ) ≠ 1)]
    have := ZMod.val_lt (e x)
    omega

theorem Conjectures.Goldbach.AntOkTwoOrThreeUnitsAtMostOneNormTwo : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)),
    I ≠ ⊥ →
    ((∀ a : NumberField.RingOfIntegers K ⧸ I,
        (∃ u v : NumberField.RingOfIntegers K ⧸ I, IsUnit u ∧ IsUnit v ∧ u + v = a) ∨
        (∃ u v w : NumberField.RingOfIntegers K ⧸ I,
          IsUnit u ∧ IsUnit v ∧ IsUnit w ∧ u + v + w = a)) ↔
      (∀ P Q : Ideal (NumberField.RingOfIntegers K),
        P.IsPrime → Q.IsPrime → I ≤ P → I ≤ Q →
        P.absNorm = 2 → Q.absNorm = 2 → P = Q))) := by
  classical
  intro K _ _ I hI
  let R := NumberField.RingOfIntegers K
  let S := R ⧸ I
  let mk : R →+* S := Ideal.Quotient.mk I
  constructor
  · intro hAll P Q hP hQ hIP hIQ hP2 hQ2
    by_contra hne
    have hPmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime (by
      intro h
      exact hI (le_bot_iff.mp (h ▸ hIP))) hP
    have hx : ∃ x : R, x ∈ P ∧ x ∉ Q := by
      by_contra! h
      exact hne (hPmax.eq_of_le hQ.ne_top (fun _ hr => h _ hr))
    obtain ⟨x, hxP, hxQ⟩ := hx
    let fP := Ideal.Quotient.factor hIP
    let fQ := Ideal.Quotient.factor hIQ
    let : P.IsPrime := hP
    let : Q.IsPrime := hQ
    obtain ⟨hPzero, hPone⟩ := norm_two_residue P hP2
    obtain ⟨hQzero, hQone⟩ := norm_two_residue Q hQ2
    rcases hAll (mk x) with ⟨u, v, hu, hv, huv⟩ | ⟨u, v, w, hu, hv, hw, huv⟩
    · have h := congrArg fQ huv
      rw [map_add, hQone _ (hu.map fQ).ne_zero, hQone _ (hv.map fQ).ne_zero, hQzero] at h
      exact hxQ (Ideal.Quotient.eq_zero_iff_mem.mp h.symm)
    · have h := congrArg fP huv
      rw [map_add, map_add, hPone _ (hu.map fP).ne_zero, hPone _ (hv.map fP).ne_zero,
        hPone _ (hw.map fP).ne_zero, hPzero, zero_add] at h
      exact one_ne_zero (h.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hxP))
  · intro hUnique a
    let J := {P : Ideal R // P.IsPrime ∧ I ≤ P}
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
    have hFin : {P : Ideal R | P.IsPrime ∧ I ≤ P}.Finite :=
      (Ring.HasFiniteQuotients.finite_setOfPred_mem x hx0).subset (fun _ h => h.2 hx)
    let : Fintype J := hFin.fintype
    have hbot (j : J) : j.val ≠ ⊥ := by
      intro h
      exact hI (le_bot_iff.mp (h ▸ j.property.2))
    have hmax (j : J) : j.val.IsMaximal :=
      Ring.DimensionLEOne.maximalOfPrime (hbot j) j.property.1
    let f (j : J) : S →+* R ⧸ j.val := Ideal.Quotient.factor j.property.2
    have hcop : Pairwise (fun i j : J => IsCoprime i.val j.val) := by
      intro i j hij
      apply Ideal.isCoprime_iff_sup_eq.mpr
      exact Ideal.IsMaximal.coprime_of_ne (hmax i) (hmax j) (fun h => hij (Subtype.ext h))
    have unit_of_residues (u : S) (hu : ∀ j, f j u ≠ 0) : IsUnit u := by
      by_contra hn
      obtain ⟨M, hM, huM⟩ := exists_max_ideal_of_mem_nonunits hn
      let P : Ideal R := Ideal.comap mk M
      let : M.IsPrime := hM.isPrime
      have hP : P.IsPrime := Ideal.comap_isPrime mk M
      have hIP : I ≤ P := by
        intro r hr
        change mk r ∈ M
        have hz : mk r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
        rw [hz]
        exact M.zero_mem
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
      exact hu ⟨P, hP, hIP⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr huM)
    -- Prescribe two nonzero residues at each prime and lift the first by CRT.
    have binary (b : S) (hb : ∀ j, j.val.absNorm = 2 → f j b = 0) :
        ∃ u v : S, IsUnit u ∧ IsUnit v ∧ u + v = b := by
      have hlocal (j : J) : ∃ c : R ⧸ j.val, c ≠ 0 ∧ f j b - c ≠ 0 := by
        let : j.val.IsPrime := j.property.1
        by_cases hj : j.val.absNorm = 2
        · refine ⟨1, one_ne_zero, ?_⟩
          rw [hb j hj, zero_sub]
          exact neg_ne_zero.mpr one_ne_zero
        · obtain ⟨u, v, hu, hv, huv⟩ :=
            (Conjectures.Goldbach.AntOkResidueUnitSumIffNormNeTwo K j.val j.property.1 (hbot j)).mpr
              hj (f j b)
          exact ⟨u, hu.ne_zero, by rw [← huv, add_sub_cancel_left]; exact hv.ne_zero⟩
      choose c hc hbc using hlocal
      obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hcop c
      refine ⟨mk r, b - mk r, unit_of_residues _ (fun j => ?_), unit_of_residues _ (fun j => ?_), by abel⟩
      · change Ideal.Quotient.mk j.val r ≠ 0
        rw [hr j]
        exact hc j
      · rw [map_sub]
        change f j b - Ideal.Quotient.mk j.val r ≠ 0
        rw [hr j]
        exact hbc j
    by_cases hz : ∀ j, j.val.absNorm = 2 → f j a = 0
    · exact Or.inl (binary a hz)
    · push Not at hz
      obtain ⟨i, hi, hia⟩ := hz
      have hb : ∀ j, j.val.absNorm = 2 → f j (a - 1) = 0 := by
        intro j hj
        have hji : j = i := Subtype.ext
          (hUnique j.val i.val j.property.1 i.property.1 j.property.2 i.property.2 hj hi)
        subst j
        rw [map_sub, map_one, (norm_two_residue i.val hi).2 _ hia, sub_self]
      obtain ⟨u, v, hu, hv, huv⟩ := binary (a - 1) hb
      exact Or.inr ⟨u, v, 1, hu, hv, isUnit_one, by rw [huv, sub_add_cancel]⟩
