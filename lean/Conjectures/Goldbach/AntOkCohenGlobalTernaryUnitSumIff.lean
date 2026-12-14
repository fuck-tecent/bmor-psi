import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations

private lemma isUnit_mk_iff_not_mem_primes {R : Type*} [CommRing R]
    (I : Ideal R) (x : R) :
    IsUnit (Ideal.Quotient.mk I x) ↔ ∀ P : Ideal R, P.IsPrime → I ≤ P → x ∉ P := by
  constructor
  · rintro ⟨u, hu⟩ P hP hIP hxP
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (R ⧸ I)ˣ) : R ⧸ I)
    have h1 : Ideal.Quotient.mk I (x * y) = 1 := by
      rw [map_mul, ← hu, hy, Units.mul_inv]
    have hsub : x * y - 1 ∈ I := Ideal.Quotient.eq.mp (by simpa using h1)
    have h1P : (1 : R) ∈ P := by
      have := P.sub_mem (P.mul_mem_right y hxP) (hIP hsub)
      simpa using this
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  · intro hall
    have htop : Ideal.span ({x} : Set R) ⊔ I = ⊤ := by
      by_contra hne
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
      have hIM : I ≤ M := le_trans le_sup_right hle
      have hxM : x ∈ M := (le_trans le_sup_left hle) (Ideal.subset_span (Set.mem_singleton x))
      exact hall M hMmax.isPrime hIM hxM
    have h1mem : (1 : R) ∈ Ideal.span ({x} : Set R) ⊔ I := htop ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨a, ha, b, hb, hab⟩ := h1mem
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨y, rfl⟩ := ha
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I y, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    have hEq : x * y - 1 = -b := by
      calc
        x * y - 1 = x * y - (x * y + b) := by rw [hab]
        _ = -b := by ring
    rw [hEq]
    exact I.neg_mem hb

private lemma ok_absNorm_ne_zero {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (hPne : P ≠ ⊥) : P.absNorm ≠ 0 := by
  have hex : ∃ π ∈ P, π ≠ 0 := by
    by_contra h
    push Not at h
    apply hPne
    ext x
    simp only [Ideal.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ P.zero_mem⟩
  obtain ⟨π, hπP, hπ0⟩ := hex
  have hle : Ideal.span ({π} : Set (NumberField.RingOfIntegers K)) ≤ P :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπP)
  have hdvd : P.absNorm ∣ (Ideal.span ({π} : Set (NumberField.RingOfIntegers K))).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  have hspan : (Ideal.span ({π} : Set (NumberField.RingOfIntegers K))).absNorm ≠ 0 := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hπ0)
  intro h0
  rw [h0, zero_dvd_iff] at hdvd
  exact hspan hdvd

private lemma exists_finset_primes_above {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ S : Finset (Ideal R), ∀ P : Ideal R, P ∈ S ↔ P.IsPrime ∧ I ≤ P := by
  classical
  obtain ⟨f, hfprime, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors I hI
  have hfeq : f.prod = I := associated_iff_eq.mp hprod
  refine ⟨f.toFinset, fun P => ?_⟩
  rw [Multiset.mem_toFinset]
  constructor
  · intro hPf
    have hPp : Prime P := hfprime P hPf
    refine ⟨Ideal.isPrime_of_prime hPp, ?_⟩
    rw [← hfeq]
    exact Ideal.le_of_dvd (Multiset.dvd_prod hPf)
  · rintro ⟨hPprime, hIP⟩
    have hPne : P ≠ ⊥ := fun h0 => hI (le_bot_iff.mp (h0 ▸ hIP))
    have hPp : Prime P := Ideal.prime_of_isPrime hPne hPprime
    have hdvd : P ∣ f.prod := by rw [hfeq]; exact Ideal.dvd_iff_le.mpr hIP
    clear hfeq hprod hI I hIP
    induction f using Multiset.induction_on with
    | empty =>
      simp only [Multiset.prod_zero] at hdvd
      exact absurd (isUnit_of_dvd_one hdvd) hPp.not_isUnit
    | cons Q s ih =>
      rw [Multiset.prod_cons] at hdvd
      rcases hPp.dvd_or_dvd hdvd with hPQ | hPs
      · have hQp : Prime Q := hfprime Q (Multiset.mem_cons_self Q s)
        have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQp
        have hQmax : Q.IsMaximal := hQprime.isMaximal hQp.ne_zero
        have hle : Q ≤ P := Ideal.le_of_dvd hPQ
        have heq : Q = P := hQmax.eq_of_le hPprime.ne_top hle
        rw [← heq]
        exact Multiset.mem_cons_self Q s
      · exact Multiset.mem_cons_of_mem
          (ih (fun R' hR' => hfprime R' (Multiset.mem_cons_of_mem hR')) hPs)

private lemma exists_ne_two_of_absNorm_ne_two {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (hP : P.IsPrime) (hPne : P ≠ ⊥)
    (hne2 : P.absNorm ≠ 2) (a : NumberField.RingOfIntegers K ⧸ P) :
    ∃ u : NumberField.RingOfIntegers K ⧸ P, u ≠ 0 ∧ u ≠ a := by
  classical
  have : Infinite (NumberField.RingOfIntegers K) :=
    Infinite.of_injective (Nat.cast : ℕ → NumberField.RingOfIntegers K) Nat.cast_injective
  have hne0 : P.absNorm ≠ 0 := ok_absNorm_ne_zero P hPne
  have hne1 : P.absNorm ≠ 1 := fun h1 => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hge3 : 3 ≤ Nat.card (NumberField.RingOfIntegers K ⧸ P) := by
    change 3 ≤ Submodule.cardQuot P
    rw [← Ideal.absNorm_apply]
    omega
  have : Finite (NumberField.RingOfIntegers K ⧸ P) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (NumberField.RingOfIntegers K ⧸ P) := Fintype.ofFinite _
  have hfcard : 3 ≤ Fintype.card (NumberField.RingOfIntegers K ⧸ P) := by
    rw [← Nat.card_eq_fintype_card]; exact hge3
  have hlt : ({0, a} : Finset (NumberField.RingOfIntegers K ⧸ P)).card <
      (Finset.univ : Finset (NumberField.RingOfIntegers K ⧸ P)).card := by
    have hle : ({0, a} : Finset (NumberField.RingOfIntegers K ⧸ P)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    rw [Finset.card_univ]; omega
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, hu.1, hu.2⟩

private lemma norm_two_no_ternary_zero {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (hP2 : P.absNorm = 2)
    (u v w : NumberField.RingOfIntegers K ⧸ P) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    u + v + w ≠ 0 := by
  classical
  have : Infinite (NumberField.RingOfIntegers K) :=
    Infinite.of_injective (Nat.cast : ℕ → NumberField.RingOfIntegers K) Nat.cast_injective
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
    change Submodule.cardQuot P = 2
    rw [← Ideal.absNorm_apply, hP2]
  have : Finite (NumberField.RingOfIntegers K ⧸ P) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (NumberField.RingOfIntegers K ⧸ P) := Fintype.ofFinite _
  have hfcard : Fintype.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have h01 : (0 : NumberField.RingOfIntegers K ⧸ P) ≠ 1 := by
    intro h
    have hsub : Subsingleton (NumberField.RingOfIntegers K ⧸ P) := subsingleton_of_zero_eq_one h
    have := (Fintype.card_le_one_iff_subsingleton (α := NumberField.RingOfIntegers K ⧸ P)).mpr hsub
    omega
  have hall : ∀ x : NumberField.RingOfIntegers K ⧸ P, x = 0 ∨ x = 1 := by
    intro x
    have hsub : ({0, 1} : Finset (NumberField.RingOfIntegers K ⧸ P)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair h01, hfcard]
    have hmem : x ∈ ({0, 1} : Finset _) := by rw [hsub]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hu1 : u = 1 := (hall u).resolve_left hu
  have hv1 : v = 1 := (hall v).resolve_left hv
  have hw1 : w = 1 := (hall w).resolve_left hw
  have h11 : (1 : NumberField.RingOfIntegers K ⧸ P) + 1 = 0 := by
    rcases hall ((1 : NumberField.RingOfIntegers K ⧸ P) + 1) with h | h
    · exact h
    · exfalso
      have : (1 : NumberField.RingOfIntegers K ⧸ P) + 1 = 1 + 0 := by rw [add_zero]; exact h
      exact h01 (add_left_cancel this).symm
  rw [hu1, hv1, hw1, h11, zero_add]
  exact h01.symm

theorem Conjectures.Goldbach.AntOkCohenGlobalTernaryUnitSumIff : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)),
    I ≠ ⊥ →
    ((∀ a : NumberField.RingOfIntegers K ⧸ I,
        ∃ u v w : NumberField.RingOfIntegers K ⧸ I,
          IsUnit u ∧ IsUnit v ∧ IsUnit w ∧ u + v + w = a) ↔
      (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → I ≤ P → P.absNorm ≠ 2))) := by
  intro K _ _ I hI
  constructor
  · intro hall P hP hIP hP2
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := hall 0
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hxP : x ∉ P := (isUnit_mk_iff_not_mem_primes I x).mp hu P hP hIP
    have hyP : y ∉ P := (isUnit_mk_iff_not_mem_primes I y).mp hv P hP hIP
    have hzP : z ∉ P := (isUnit_mk_iff_not_mem_primes I z).mp hw P hP hIP
    have hxyz : Ideal.Quotient.mk P x + Ideal.Quotient.mk P y + Ideal.Quotient.mk P z = 0 := by
      have h1 : x + y + z ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [map_add] using huvw)
      rw [← map_add, ← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIP h1)
    exact norm_two_no_ternary_zero P hP2 (Ideal.Quotient.mk P x) (Ideal.Quotient.mk P y)
      (Ideal.Quotient.mk P z)
      (fun h => hxP (Ideal.Quotient.eq_zero_iff_mem.mp h))
      (fun h => hyP (Ideal.Quotient.eq_zero_iff_mem.mp h))
      (fun h => hzP (Ideal.Quotient.eq_zero_iff_mem.mp h)) hxyz
  · intro hno2 a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨S, hS⟩ := exists_finset_primes_above I hI
    have hcop : Pairwise (Function.onFun IsCoprime (fun P : {P // P ∈ S} => P.1)) := by
      intro P Q hPQ
      have hP_info := (hS P.1).mp P.2
      have hQ_info := (hS Q.1).mp Q.2
      have hPne : P.1 ≠ ⊥ := fun h0 => hI (le_bot_iff.mp (h0 ▸ hP_info.2))
      have hPmax : P.1.IsMaximal := hP_info.1.isMaximal hPne
      change IsCoprime P.1 Q.1
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have heq : P.1 = P.1 ⊔ Q.1 := hPmax.eq_of_le hne le_sup_left
      have hQP : Q.1 ≤ P.1 := le_trans le_sup_right heq.symm.le
      have hQne : Q.1 ≠ ⊥ := fun h0 => hI (le_bot_iff.mp (h0 ▸ hQ_info.2))
      have hQmax : Q.1.IsMaximal := hQ_info.1.isMaximal hQne
      exact hPQ (Subtype.ext (hQmax.eq_of_le hP_info.1.ne_top hQP).symm)
    have hchoose : ∀ P : {P // P ∈ S},
        ∃ v : NumberField.RingOfIntegers K ⧸ P.1,
          v ≠ 0 ∧ v ≠ Ideal.Quotient.mk P.1 (r - 1) := by
      intro P
      have hP_info := (hS P.1).mp P.2
      have hPne : P.1 ≠ ⊥ := fun h0 => hI (le_bot_iff.mp (h0 ▸ hP_info.2))
      exact exists_ne_two_of_absNorm_ne_two P.1 hP_info.1 hPne
        (hno2 P.1 hP_info.1 hP_info.2) (Ideal.Quotient.mk P.1 (r - 1))
    choose g hg0 hga using hchoose
    obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hcop g
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx_at : ∀ P : {P // P ∈ S}, Ideal.Quotient.mk P.1 x = g P := fun P => congrFun hy P
    refine ⟨Ideal.Quotient.mk I 1, Ideal.Quotient.mk I x, Ideal.Quotient.mk I (r - 1 - x),
      ?_, ?_, ?_, ?_⟩
    · rw [map_one]; exact isUnit_one
    · rw [isUnit_mk_iff_not_mem_primes]
      intro P hP hIP hxP
      have hmem : P ∈ S := (hS P).mpr ⟨hP, hIP⟩
      have h0 : Ideal.Quotient.mk P x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxP
      exact hg0 ⟨P, hmem⟩ (by rw [← hx_at ⟨P, hmem⟩, h0])
    · rw [isUnit_mk_iff_not_mem_primes]
      intro P hP hIP hrxP
      have hmem : P ∈ S := (hS P).mpr ⟨hP, hIP⟩
      have hEq : Ideal.Quotient.mk P (r - 1) = Ideal.Quotient.mk P x := Ideal.Quotient.eq.mpr hrxP
      exact hga ⟨P, hmem⟩ (by rw [← hx_at ⟨P, hmem⟩, hEq])
    · rw [← map_add, ← map_add]
      congr 1
      ring
