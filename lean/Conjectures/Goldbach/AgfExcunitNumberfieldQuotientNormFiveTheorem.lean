import Mathlib

namespace ExcFive

private def Good {R : Type} [CommRing R] (u : R) : Prop := IsUnit u ∧ IsUnit (1-u)

private lemma send {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {u : R} (h : Good u) : Good (f u) :=
  ⟨h.1.map f, by simpa using h.2.map f⟩

private lemma field_criterion (F : Type) [Field F] [Finite F] :
    (∀ a : F, ∃ u v : F, Good u ∧ Good v ∧ u + v = a) ↔ 5 ≤ Nat.card F := by
  classical
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  have avoid (x : F) : Good x ↔ x ≠ 0 ∧ x ≠ 1 := by
    rw [Good, isUnit_iff_ne_zero, isUnit_iff_ne_zero, sub_ne_zero, show (1 : F) ≠ x ↔ x ≠ 1 from ne_comm]
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,e⟩ := h (1+1)
    obtain ⟨x,y,hx,hy,f⟩ := h a
    rw [avoid] at ha hb hx hy
    have hn : a - 1 ≠ 0 := sub_ne_zero.mpr ha.2
    have ho : a - 1 ≠ 1 := by
      intro g
      apply hb.1
      linear_combination e - g
    have hd : a - 1 ≠ a := by simp
    have hx1 : x ≠ a := by
      intro g
      apply hy.1
      linear_combination f - g
    have hx2 : x ≠ a - 1 := by
      intro g
      apply hy.2
      linear_combination f - g
    have hc := Finset.card_le_univ ({x,a-1,a,1,0} : Finset F)
    simpa [Finset.card_insert_of_notMem, hx1, hx2, hx.1, hx.2, hn, ho, hd, ha.1, ha.2] using hc
  · intro hc a
    have hs : ({0,1,a,a-1} : Finset F).card < (Finset.univ : Finset F).card := by
      rw [Finset.card_univ]
      have h1 := Finset.card_insert_le (0 : F) {1,a,a-1}
      have h2 := Finset.card_insert_le (1 : F) {a,a-1}
      have h3 := Finset.card_insert_le a {a-1}
      rw [Finset.card_singleton] at h3
      omega
    obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    refine ⟨x, a-x, (avoid _).mpr ⟨hx.1,hx.2.1⟩, (avoid _).mpr ⟨?_,?_⟩, by abel⟩
    · exact sub_ne_zero.mpr (Ne.symm hx.2.2.1)
    · intro h
      apply hx.2.2.2
      linear_combination -h

end ExcFive

open ExcFive

theorem Conjectures.Goldbach.AgfExcunitNumberfieldQuotientNormFiveTheorem : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (I : Ideal (NumberField.RingOfIntegers K)),
    I ≠ ⊥ →
    ((∀ a : NumberField.RingOfIntegers K ⧸ I,
        ∃ u v : NumberField.RingOfIntegers K ⧸ I,
          IsUnit u ∧ IsUnit (1 - u) ∧ IsUnit v ∧ IsUnit (1 - v) ∧ u + v = a) ↔
      (∀ P : Ideal (NumberField.RingOfIntegers K),
        P.IsPrime → P ≠ ⊥ → I ≤ P → 5 ≤ Nat.card (NumberField.RingOfIntegers K ⧸ P)))) := by
  classical
  intro K _ _ I hI
  let R := NumberField.RingOfIntegers K
  have local_pair (P : Ideal R) (hp : P.IsPrime) (hne : P ≠ ⊥) :
      (∀ a : R ⧸ P, ∃ u v : R ⧸ P, Good u ∧ Good v ∧ u + v = a) ↔
        5 ≤ Nat.card (R ⧸ P) := by
    have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne hp
    let _ := Ideal.Quotient.field P
    have hf : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by
      rw [← Ideal.absNorm_eq_natCard]
      exact mt Ideal.absNorm_eq_zero_iff.mp hne)
    exact field_criterion _
  constructor
  · intro hall P hp hne hle
    apply (local_pair P hp hne).mp
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.factor_surjective hle a
    obtain ⟨u,v,h1,h2,h3,h4,e⟩ := hall b
    let f := Ideal.Quotient.factor hle
    exact ⟨f u, f v, send f ⟨h1,h2⟩, send f ⟨h3,h4⟩, by rw [← map_add,e]⟩
  · intro hgood a
    let F := (UniqueFactorizationMonoid.factors I).toFinset
    let n (P : F) := (UniqueFactorizationMonoid.factors I).count (P : Ideal R)
    let T (P : F) := R ⧸ ((P : Ideal R) ^ n P)
    let e := IsDedekindDomain.quotientEquivPiFactors hI
    have coords (j : F) : ∃ u v : T j, Good u ∧ Good v ∧ u+v = e a j := by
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
      have lift (x : T j) (h : Good (f x)) : Good x :=
        ⟨(reflects _).mp h.1, (reflects _).mp (by simpa using h.2)⟩
      obtain ⟨u,v,hu,hv,he⟩ := (local_pair P hp pp.ne_zero).mpr
        (hgood P hp pp.ne_zero hle) (f (e a j))
      obtain ⟨w,hw⟩ := Ideal.Quotient.factor_surjective incl u
      have hv' : f (e a j - w) = v := by rw [map_sub,hw,← he]; abel
      exact ⟨w, e a j-w, lift _ (hw.symm ▸ hu), lift _ (hv'.symm ▸ hv), by abel⟩
    choose u v hu hv huv using coords
    have back (x : ∀ j : F, T j) (h : ∀ j, Good (x j)) : Good (e.symm x) :=
      send e.symm.toRingHom ⟨Pi.isUnit_iff.mpr (fun j => (h j).1),
        Pi.isUnit_iff.mpr (fun j => (h j).2)⟩
    have hs : u+v = e a := funext huv
    exact ⟨e.symm u, e.symm v, (back u hu).1, (back u hu).2, (back v hv).1,
      (back v hv).2, by rw [←map_add,hs]; exact e.symm_apply_apply _⟩
