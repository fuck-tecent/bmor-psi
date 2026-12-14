import Mathlib

-- The residue-field lemma adapts the proof by yaxin-lin, upstream d964a8b0a2d4.
-- Cohen, 1956. Distinct prime powers are recombined by the Dedekind-domain Chinese remainder theorem.
private lemma residue_pair (K : Type) [Field K] [NumberField K] (P : Ideal (NumberField.RingOfIntegers K))
    (hP : P.IsPrime) (hne : P ≠ ⊥) :
    ((∀ a : NumberField.RingOfIntegers K ⧸ P,
        ∃ u v : NumberField.RingOfIntegers K ⧸ P, IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      P.absNorm ≠ 2) := by
  have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne hP
  let _ := Ideal.Quotient.field P
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ P) = Ideal.absNorm P :=
    (Ideal.absNorm_eq_natCard P).symm
  have h0 : Ideal.absNorm P ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact h0)
  have hunits : Nat.card (NumberField.RingOfIntegers K ⧸ P)ˣ = Ideal.absNorm P - 1 := by
    rw [Nat.card_units, hcard]
  have h1 : Ideal.absNorm P ≠ 1 := fun h =>
    hP.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  constructor
  · intro h h2
    obtain ⟨u, v, hu, hv, huv⟩ := h 1
    have hs : Subsingleton (NumberField.RingOfIntegers K ⧸ P)ˣ := by
      rw [← Finite.card_le_one_iff_subsingleton, hunits, h2]
    have hu1 : u = 1 := by
      have := Subsingleton.elim hu.unit 1
      simpa using congrArg Units.val this
    have hv1 : v = 1 := by
      have := Subsingleton.elim hv.unit 1
      simpa using congrArg Units.val this
    rw [hu1, hv1] at huv
    have : (1 : NumberField.RingOfIntegers K ⧸ P) = 0 := by
      have := congrArg (fun x => x - 1) huv
      simp at this
    exact one_ne_zero this
  · intro h2 a
    by_cases ha : a = 0
    · refine ⟨1, -1, isUnit_one, isUnit_one.neg, ?_⟩
      rw [ha]; ring
    · have hnt : Nontrivial (NumberField.RingOfIntegers K ⧸ P)ˣ := by
        rw [← Finite.one_lt_card_iff_nontrivial, hunits]
        omega
      obtain ⟨w, hw⟩ := exists_ne (IsUnit.mk0 a ha).unit
      refine ⟨(w : NumberField.RingOfIntegers K ⧸ P), a - w, w.isUnit, ?_, by ring⟩
      refine IsUnit.mk0 _ ?_
      intro hz
      apply hw
      ext
      simp only [IsUnit.unit_spec]
      exact (sub_eq_zero.mp hz).symm

theorem Conjectures.Goldbach.AntOkCohenGlobalBinaryUnitSumIff : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)),
    I ≠ ⊥ →
    ((∀ a : NumberField.RingOfIntegers K ⧸ I,
        ∃ u v : NumberField.RingOfIntegers K ⧸ I, IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → I ≤ P → P.absNorm ≠ 2))) := by

  classical
  intro K _ _ I hI
  let R := NumberField.RingOfIntegers K
  constructor
  · intro hall P hP hIP
    have hP0 : P ≠ ⊥ := fun e => hI (le_antisymm (e ▸ hIP) bot_le)
    apply (residue_pair K P hP hP0).mp
    let f := Ideal.Quotient.factor hIP
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.factor_surjective hIP a
    obtain ⟨x,y,hx,hy,he⟩ := hall b
    exact ⟨f x,f y,hx.map f,hy.map f,by rw [← map_add,he]⟩
  · intro hgood a
    let F := (UniqueFactorizationMonoid.factors I).toFinset
    let n (P : F) := (UniqueFactorizationMonoid.factors I).count (P : Ideal R)
    let T (P : F) := R ⧸ ((P : Ideal R) ^ n P)
    let e := IsDedekindDomain.quotientEquivPiFactors hI
    have coords (j : F) : ∃ u v : T j, IsUnit u ∧ IsUnit v ∧ u+v = e a j := by
      let P : Ideal R := j.val
      have mem : P ∈ UniqueFactorizationMonoid.factors I := Multiset.mem_toFinset.mp j.property
      have pp := UniqueFactorizationMonoid.prime_of_factor P mem
      have hp := Ideal.isPrime_of_prime pp
      have hle : I ≤ P := Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_factors mem)
      have hn : n j ≠ 0 := Nat.ne_of_gt (Multiset.count_pos.mpr mem)
      have incl : P ^ n j ≤ P := Ideal.pow_le_self hn
      let f := Ideal.Quotient.factor incl
      have reflects (b : T j) : IsUnit (f b) ↔ IsUnit b := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk P hn).symm
      obtain ⟨u,v,hu,hv,he⟩ := (residue_pair K P hp pp.ne_zero).mpr (hgood P hp hle) (f (e a j))
      obtain ⟨w,hw⟩ := Ideal.Quotient.factor_surjective incl u
      have h₂ : f (e a j - w) = v := by rw [map_sub,hw,← he]; abel
      exact ⟨w,e a j-w,(reflects w).mp (hw.symm ▸ hu),
        (reflects _).mp (h₂.symm ▸ hv), by abel⟩
    choose u v hu hv huv using coords
    have h₁ : IsUnit u := Pi.isUnit_iff.mpr hu
    have h₂ : IsUnit v := Pi.isUnit_iff.mpr hv
    have hs : u+v = e a := funext huv
    exact ⟨e.symm u,e.symm v,h₁.map e.symm,h₂.map e.symm,by rw [←map_add,hs]; exact e.symm_apply_apply _⟩
