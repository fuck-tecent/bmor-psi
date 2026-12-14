import Conjectures.Goldbach.Ogp14SecondUnion14.Discriminant

open OAI.NumberTheory.Transcendence Arith Local Arith.Prime.PIT NumberField Module Finset
open scoped Classical NumberField
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma places_card (field : Type) [Field field] [NumberField field] (prime : Nat.Primes) :
    (ones field prime).card = (EAOne.bucket field prime.val).card := by
  refine card_bij (fun place _ => place.asIdeal) ?_ ?_ ?_
  · intro place mem
    obtain ⟨hp,hf⟩ := mem_filter.mp mem
    have eq : place.asIdeal.absNorm = prime.val := by
      rw [place.absNorm_eq,mem_pPlaces.mp hp,hf,pow_one]
    exact mem_filter.mpr ⟨EAOne.mem_one.mpr ⟨eq.le,place.ne_bot,place.isPrime,
      eq.symm ▸ prime.property⟩,eq⟩
  · exact fun _ _ _ _ eq => IsDedekindDomain.HeightOneSpectrum.ext eq
  · intro ideal mem
    obtain ⟨hi,eq⟩ := mem_filter.mp mem
    obtain ⟨_,hn,hp,_⟩ := EAOne.mem_one.mp hi
    let place : FinPlace field := ⟨ideal,hp,hn⟩
    obtain ⟨same,hf⟩ := prime.property.pow_eq_iff.mp (place.absNorm_eq.symm.trans eq)
    exact ⟨place,mem_filter.mpr ⟨mem_pPlaces.mpr same,hf⟩,rfl⟩

variable {grp : Type} [Group grp]

def CleanAt (quot : GQ →* grp) (prime : Nat.Primes) : Prop :=
  ∀ (emb : qbar →+* Qpbar prime.val), ∀ elem ∈ inertia prime.val, quot (resQ emb elem) = 1

structure CleanQuotient (quot : GQ →* grp) (excluded : Finset ℕ) : Prop where
  onto : Function.Surjective quot
  localConst : IsLocallyConstant quot
  clean : ∀ prime : Nat.Primes, prime.val ∉ excluded → CleanAt quot prime

variable [Fintype grp] {quot : GQ →* grp} {excluded : Finset ℕ}

def conjugators (sub : Subgroup grp) (elem : grp) :=
  univ.filter fun conj => conj⁻¹ * elem * conj ∈ sub

lemma subgroup_card (sub : Subgroup grp) :
    (univ.filter (fun elem : grp => elem ∈ sub)).card = Nat.card sub := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun elem => elem ∈ sub)).symm

theorem fixed_field (good : CleanQuotient quot excluded) (sub : Subgroup grp) :
    ∃ (field : Type) (_ : Field field) (_ : NumberField field),
      finrank ℚ field = sub.index ∧ (discr field).natAbs.primeFactors ⊆ excluded ∧
      ∀ prime : Nat.Primes, prime.val ∉ excluded →
        ((conjugators sub (quot (Cyclic.F prime))).card : ℝ) =
          (Nat.card sub : ℝ) * EAOne.a field prime.val := by
  obtain ⟨ext,_,he⟩ := exists_GK_eq (sub.comap quot) (good.localConst sub)
  have clean (prime : Nat.Primes) (out : prime.val ∉ excluded) (emb : qbar →+* Qpbar prime.val) :
      inertia prime.val ≤ localGal ext emb := by
    intro elem mem
    rw [mem_localGal,he,Subgroup.mem_comap,good.clean prime out emb elem mem]
    exact sub.one_mem
  refine ⟨ext,inferInstance,inferInstance,?_,?_,?_⟩
  · rw [← index_GK,he,Subgroup.index_comap_of_surjective _ good.onto]
  · intro prime mem
    by_contra out
    let pos : Nat.Primes := ⟨prime,Nat.prime_of_mem_primeFactors mem⟩
    let _ : Fact pos.val.Prime := ⟨pos.property⟩
    exact (not_dvd_discr_iff pos.val ext).mpr (clean pos out)
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors mem)))
  · intro prime out
    have eq := Cyclic.sym_membership he (clean prime out) good.onto 1
    rw [sum_boole,sum_boole,places_card,subgroup_card] at eq
    exact eq

def ShortList (excluded : Finset ℕ) (size cnt : ℕ) : Prop :=
  excluded.card ≤ cnt ∧ ∀ prime ∈ excluded, prime ≤ size

theorem orbit_of_quotient {size cnt : ℕ} (hs : 1 ≤ size) (few : ShortList excluded size cnt)
    (good : CleanQuotient quot excluded) (sub : Subgroup grp) (dim : sub.index ≤ size^4)
    (score : ℕ → ℝ) (vanish : ∀ prime : Nat.Primes, prime.val ∈ excluded → score prime.val = 0)
    (count : ∀ prime : Nat.Primes, prime.val ∉ excluded →
      ((conjugators sub (quot (Cyclic.F prime))).card : ℝ) =
        (Nat.card sub : ℝ) * score prime.val) :
    orbit (5 * (cnt : ℝ)) size score := by
  obtain ⟨field,_,_,degree,supp,measure⟩ := fixed_field good sub
  have bound := degree.le.trans dim
  refine ⟨field,inferInstance,inferInstance,bound,?_,excluded,?_,?_⟩
  · refine (log_discriminant field hs bound ((card_le_card supp).trans few.1)
      (fun prime mem => few.2 prime (supp mem))).trans ?_
    have real : (1 : ℝ) ≤ size := by exact_mod_cast hs
    apply mul_le_mul _ (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg real)
      (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (by positivity)
  · linarith [show (excluded.card : ℝ) ≤ cnt by exact_mod_cast few.1,
      Nat.cast_nonneg (α := ℝ) cnt]
  · intro prime hp
    let pos : Nat.Primes := ⟨prime,hp⟩
    have nonneg := (EAOne.bucket_le field prime).1
    by_cases mem : prime ∈ excluded
    · rw [vanish pos mem]
      exact ⟨le_rfl,nonneg,fun out => (out mem).elim⟩
    have nz : (Nat.card sub : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have eq : score prime = EAOne.a field prime := mul_left_cancel₀ nz
      ((count pos mem).symm.trans (measure pos mem))
    exact ⟨eq.symm ▸ nonneg,eq.le,fun _ => eq⟩

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
