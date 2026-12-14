import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealTypeIDensity
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PureDiscriminant
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealMertens

namespace MaynardPrimeLattice

open NumberField Finset Polynomial MaynardMaximal MaynardFullLocalIdeals MaynardCoefficientMinima
open MaynardIdealTypeI MaynardConductor MaynardLocalFactors IncompleteNormTypeI
open scoped Classical Polynomial

noncomputable section

variable {K : Type*} [Field K] {p m n θ : ℕ} [hp : Fact p.Prime]

private theorem quotient_charP (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    CharP (𝓞 K ⧸ P.val) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast (Ideal.Quotient.mk P.val) p,Ideal.Quotient.eq_zero_iff_mem]
  have h := (Ideal.mem_of_liesOver P.val (Ideal.span {(p:ℤ)}) (p:ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))
  simpa using h

private def scalar (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    ZMod p →+* (𝓞 K ⧸ P.val) :=
  let : CharP (𝓞 K ⧸ P.val) p := quotient_charP P
  ZMod.castHom (dvd_refl p) _

private def residueMap (m : ℕ) (ω : 𝓞 K) (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    (Fin m → ZMod p) →+ (𝓞 K ⧸ P.val) where
  toFun v := ∑ i, scalar P (v i) * (Ideal.Quotient.mk P.val ω)^i.val
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply,map_add,add_mul,sum_add_distrib]

private theorem residueMap_cast (m : ℕ) (ω : 𝓞 K) (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K))
    (z : Fin m → ℤ) : residueMap m ω P (fun i => (z i:ZMod p)) = idealResidues m ω P.val z := by
  change (∑ i : Fin m, scalar P (z i:ZMod p) * (Ideal.Quotient.mk P.val ω)^i.val) =
    Ideal.Quotient.mk P.val (∑ i, (z i : 𝓞 K) * ω^i.val)
  simp only [map_intCast,map_sum,map_mul,map_pow]

private theorem residueMap_range (m : ℕ) (ω : 𝓞 K)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    (residueMap m ω P).range = (idealResidues m ω P.val).range := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    choose z hz using fun i => ZMod.intCast_surjective (v i)
    exact ⟨z,(residueMap_cast m ω P z).symm.trans (congrArg _ (funext hz))⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,residueMap_cast m ω P z⟩

private theorem residueMap_index (m : ℕ) (ω : 𝓞 K)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    (idealResidues m ω P.val).ker.index = Nat.card (residueMap m ω P).range := by
  rw [AddSubgroup.index_ker,residueMap_range]

theorem index_ge_prime (hm : 0 < m) (ω : 𝓞 K)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    p ≤ (idealResidues m ω P.val).ker.index := by
  classical
  let i : Fin m := ⟨0,hm⟩
  let f := residueMap m ω P
  let g := fun a : ZMod p => f.rangeRestrict (Pi.single i a)
  have hg (a : ZMod p) : (g a).val = scalar P a := by
    change (∑ j : Fin m, scalar P ((Pi.single i a : Fin m → ZMod p) j) * (Ideal.Quotient.mk P.val ω)^j.val) = _
    rw [sum_eq_single i]
    · simp [i]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hi : Function.Injective g := by
    intro x y he
    exact (scalar P).injective ((hg x).symm.trans ((congrArg Subtype.val he).trans (hg y)))
  have hfin : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  rw [residueMap_index]
  simpa only [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] using Nat.card_le_card_of_injective g hi

private theorem poly_eval_eq (ω : 𝓞 K) (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K))
    (v : Fin m → ZMod p) :
    eval₂RingHom (scalar P) (Ideal.Quotient.mk P.val ω) (coeffPoly v) = residueMap m ω P v := by
  rw [coeffPoly_eq_sum,map_sum]
  change _ = ∑ i : Fin m, scalar P (v i) * (Ideal.Quotient.mk P.val ω)^i.val
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]

private theorem reduction_eval (ω : 𝓞 K) (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K))
    (Q : ℤ[X]) :
    eval₂RingHom (scalar P) (Ideal.Quotient.mk P.val ω) (Q.map (Int.castRingHom (ZMod p))) =
      Ideal.Quotient.mk P.val (aeval ω Q) := by
  have h : (scalar P).comp (Int.castRingHom (ZMod p)) =
      (Ideal.Quotient.mk P.val).comp (algebraMap ℤ (𝓞 K)) := Subsingleton.elim _ _
  rw [coe_eval₂RingHom,eval₂_map,h,← eval₂_map,eval₂_at_apply,eval_map_algebraMap]

variable [NumberField K]

private theorem kernel_eq_span {ω : 𝓞 K} (hgood : ¬ p ∣ NumberField.RingOfIntegers.exponent ω)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    RingHom.ker (eval₂RingHom (scalar P) (Ideal.Quotient.mk P.val ω)) =
      Ideal.span {((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hgood P).val)} := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hgood
  let A := eval₂RingHom (scalar P) (Ideal.Quotient.mk P.val ω)
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible
    (NumberField.RingOfIntegers.irreducible_monicFactorsMod (e P))
  symm
  apply hmax.eq_of_le (RingHom.ker_ne_top A)
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  obtain ⟨Q,hQ⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective _) (e P).val
  have hmem : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod ω p :=
    hQ.symm ▸ (e P).property
  have hpair : P.val = Ideal.span {(p:𝓞 K),aeval ω Q} := by
    have h := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hgood hmem
    have heq : (⟨Q.map (Int.castRingHom (ZMod p)),hmem⟩ :
        NumberField.RingOfIntegers.monicFactorsMod ω p) = e P := Subtype.ext hQ
    rw [heq] at h
    simpa only [e,Equiv.symm_apply_apply] using h
  change (e P).val ∈ RingHom.ker (eval₂RingHom (scalar P) (Ideal.Quotient.mk P.val ω))
  rw [← hQ,RingHom.mem_ker,reduction_eval,Ideal.Quotient.eq_zero_iff_mem,hpair]
  exact Ideal.subset_span (by simp)


theorem index_eq (m : ℕ) {ω : 𝓞 K} (hgood : ¬ p ∣ NumberField.RingOfIntegers.exponent ω)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    (idealResidues m ω P.val).ker.index = p ^ min m (P.val.inertiaDeg ℤ) := by
  classical
  let Q := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hgood P
  let f := residueMap m ω P
  have hker : ((univ.filter (fun v : Fin m → ZMod p => Q.val ∣ coeffPoly v) :
      Finset (Fin m → ZMod p)) : Set (Fin m → ZMod p)) = (f.ker : Set _) := by
    ext v
    rw [mem_coe,mem_filter,and_iff_right (mem_univ _)]
    change Q.val ∣ coeffPoly v ↔ residueMap m ω P v = 0
    rw [←poly_eval_eq,←RingHom.mem_ker,kernel_eq_span hgood,Ideal.mem_span_singleton]
  have hcard : Nat.card f.ker = p^(m-Q.val.natDegree) := by
    have h := card_divisible_vectors m Q.val
      (NumberField.RingOfIntegers.irreducible_monicFactorsMod Q).ne_zero
    rw [ZMod.card,← Set.ncard_coe_finset,hker] at h
    exact h
  have he : p^(m-Q.val.natDegree) * f.ker.index = p^m := by
    rw [←hcard,f.ker.card_mul_index,Nat.card_eq_fintype_card]
    simp [ZMod.card]
  rw [residueMap_index,NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hgood P]
  change Nat.card f.range = p^min m Q.val.natDegree
  rw [← AddSubgroup.index_ker]
  apply Nat.mul_left_cancel (pow_pos hp.out.pos (m-Q.val.natDegree))
  rw [he,←pow_add,show m-Q.val.natDegree + min m Q.val.natDegree = m by omega]

theorem coefficient_index_ge_prime (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm0 : 0 < m) (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    p ≤ (coefficientLattice hn hm E P.val).toAddSubgroup.index := by
  change p ≤ (modMap hn hm E P.val).ker.index
  rw [modMap_eq_idealResidues]
  exact index_ge_prime hm0 _ P

theorem coefficient_index_eq (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hgood : ¬ p ∣ NumberField.RingOfIntegers.exponent (rootInteger hn E))
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    (coefficientLattice hn hm E P.val).toAddSubgroup.index = p^min m (P.val.inertiaDeg ℤ) := by
  change (modMap hn hm E P.val).ker.index = _
  rw [modMap_eq_idealResidues]
  exact index_eq m hgood P

theorem coefficient_index_away (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hgood : ¬ p ∣ n*θ) (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    (coefficientLattice hn hm E P.val).toAddSubgroup.index = p^min m (P.val.inertiaDeg ℤ) :=
  coefficient_index_eq hn hm E (prime_not_dvd_exponent_of_not_dvd_rad hn E hp.out hgood) P

theorem coefficient_index_sq (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hgood : ¬ p ∣ NumberField.RingOfIntegers.exponent (rootInteger hn E))
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (hN : P.val.absNorm ≠ p) :
    p^2 ≤ (coefficientLattice hn hm E P.val).toAddSubgroup.index := by
  have hpos : 0 < P.val.inertiaDeg ℤ := by
    rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hgood P]
    exact (NumberField.RingOfIntegers.irreducible_monicFactorsMod _).natDegree_pos
  have hne : P.val.inertiaDeg ℤ ≠ 1 := by
    intro he
    apply hN
    rw [← Ideal.pow_inertiaDeg p P.val,he,pow_one]
  rw [coefficient_index_eq hn hm E hgood P]
  exact Nat.pow_le_pow_right hp.out.pos (by omega)

theorem coefficient_index_sq_away (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hgood : ¬ p ∣ n*θ)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (hN : P.val.absNorm ≠ p) :
    p^2 ≤ (coefficientLattice hn hm E P.val).toAddSubgroup.index :=
  coefficient_index_sq hn hm E hm2 (prime_not_dvd_exponent_of_not_dvd_rad hn E hp.out hgood) P hN

end
end MaynardPrimeLattice

namespace MaynardProductLattice

open NumberField Finset Polynomial IncompleteNormTypeI MaynardPrimeLattice MaynardCoefficientMinima
open MaynardIdealTypeI MaynardFullLocalIdeals MaynardMaximal MaynardConductor MaynardPrimeSupport
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {m n θ : ℕ}

theorem index_dvd_norm (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) :
    (idealResidues m ω I).ker.index ∣ I.absNorm := by
  rw [AddSubgroup.index_ker, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact ⟨_, (idealResidues m ω I).range.card_mul_index.symm⟩

theorem index_pos (m : ℕ) (ω : 𝓞 K) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    0 < (idealResidues m ω I).ker.index :=
  Nat.pos_of_dvd_of_pos (index_dvd_norm m ω I)
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))

omit [NumberField K] in
theorem kernel_inf (m : ℕ) (ω : 𝓞 K) (I J : Ideal (𝓞 K)) :
    (idealResidues m ω (I ⊓ J)).ker = (idealResidues m ω I).ker ⊓ (idealResidues m ω J).ker := by
  ext z
  change Ideal.Quotient.mk _ (evalCoeffs m ω z) = 0 ↔
    Ideal.Quotient.mk I (evalCoeffs m ω z) = 0 ∧ Ideal.Quotient.mk J (evalCoeffs m ω z) = 0
  simp only [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_inf]

theorem index_mul (m : ℕ) (ω : 𝓞 K) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : I.absNorm.Coprime J.absNorm) :
    (idealResidues m ω (I*J)).ker.index =
      (idealResidues m ω I).ker.index * (idealResidues m ω J).ker.index := by
  have hc : IsCoprime I J := by
    apply Ideal.coprime_of_no_prime_ge
    intro P hp hq h
    have hg := Nat.dvd_gcd (Ideal.absNorm_dvd_absNorm_of_le hp) (Ideal.absNorm_dvd_absNorm_of_le hq)
    rw [hcop.gcd_eq_one] at hg
    exact h.ne_top (Ideal.absNorm_eq_one_iff.mp (Nat.eq_one_of_dvd_one hg))
  rw [Ideal.mul_eq_inf_of_isCoprime hc, kernel_inf]
  exact coprime_index_inf _ _ (index_pos m ω hI).ne' (index_pos m ω hJ).ne'
    (Nat.Coprime.of_dvd (index_dvd_norm m ω I) (index_dvd_norm m ω J) hcop)

private theorem eval_single (ω : 𝓞 K) (i : Fin m) (c : ℤ) :
    evalCoeffs m ω (Pi.single i c) = (c:𝓞 K)*ω^i.val := by
  change (∑ j : Fin m, ((Pi.single i c : ZVec m) j:𝓞 K)*ω^j.val) = _
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem char_dvd_index (hm : 0 < m) (ω : 𝓞 K) (I : Ideal (𝓞 K)) :
    ringChar (𝓞 K ⧸ I) ∣ (idealResidues m ω I).ker.index := by
  let f := idealResidues m ω I
  have h1 : (1 : 𝓞 K ⧸ I) ∈ f.range := by
    refine ⟨Pi.single ⟨0,hm⟩ 1, ?_⟩
    change Ideal.Quotient.mk I (evalCoeffs m ω _) = 1
    rw [eval_single]
    simp
  let u : f.range := ⟨1,h1⟩
  have hz : Nat.card f.range • (1 : 𝓞 K ⧸ I) = 0 :=
    congrArg Subtype.val (card_nsmul_eq_zero' (x:=u))
  rw [nsmul_one] at hz
  rw [AddSubgroup.index_ker]
  exact ringChar.dvd hz

theorem index_squarefree (hm : 0 < m) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (hsq : Squarefree I.absNorm) :
    (idealResidues m ω I).ker.index = I.absNorm := by
  classical
  have hI : I ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp hsq.ne_zero
  let := Ring.HasFiniteQuotients.finiteQuotient hI
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  apply Nat.dvd_antisymm (index_dvd_norm m ω I)
  apply dvd_trans _ (char_dvd_index hm ω I)
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  apply Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  apply (prime_dvd_char_iff_dvd_card p).mpr
  rw [← Nat.card_eq_fintype_card,← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
  exact (Nat.mem_primeFactors.mp hp).2.1

variable (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)

theorem coefficient_index_dvd_norm (I : Ideal (𝓞 K)) :
    (coefficientLattice hn hm E I).toAddSubgroup.index ∣ I.absNorm := by
  change (modMap hn hm E I).ker.index ∣ _
  rw [modMap_eq_idealResidues]
  exact index_dvd_norm _ _ _

theorem coefficient_index_pos {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    0 < (coefficientLattice hn hm E I).toAddSubgroup.index :=
  Nat.pos_of_dvd_of_pos (coefficient_index_dvd_norm hn hm E I)
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))

theorem coefficient_index_dvd_of_dvd {I J : Ideal (𝓞 K)} (hd : I ∣ J) :
    (coefficientLattice hn hm E I).toAddSubgroup.index ∣
      (coefficientLattice hn hm E J).toAddSubgroup.index := by
  apply AddSubgroup.index_dvd_of_le
  intro z hz
  exact (mem_coefficientLattice hn hm E I z).mpr
    (Ideal.le_of_dvd hd ((mem_coefficientLattice hn hm E J z).mp hz))

theorem coefficient_index_mono {I J : Ideal (𝓞 K)} (hd : I ∣ J) (hJ : J ≠ ⊥) :
    (coefficientLattice hn hm E I).toAddSubgroup.index ≤
      (coefficientLattice hn hm E J).toAddSubgroup.index :=
  Nat.le_of_dvd (coefficient_index_pos hn hm E hJ) (coefficient_index_dvd_of_dvd hn hm E hd)

theorem coefficient_index_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : I.absNorm.Coprime J.absNorm) :
    (coefficientLattice hn hm E (I*J)).toAddSubgroup.index =
      (coefficientLattice hn hm E I).toAddSubgroup.index *
        (coefficientLattice hn hm E J).toAddSubgroup.index := by
  change (modMap hn hm E (I*J)).ker.index =
    (modMap hn hm E I).ker.index * (modMap hn hm E J).ker.index
  simp only [modMap_eq_idealResidues]
  exact index_mul m _ hI hJ hcop

theorem coefficient_index_squarefree (hm0 : 0 < m) (I : Ideal (𝓞 K)) (hsq : Squarefree I.absNorm) :
    (coefficientLattice hn hm E I).toAddSubgroup.index = I.absNorm := by
  change (modMap hn hm E I).ker.index = _
  rw [modMap_eq_idealResidues]
  exact index_squarefree hm0 _ I hsq

theorem coefficient_index_prod {ι : Type*} (T : Finset ι) (I : ι → Ideal (𝓞 K))
    (hI : ∀ i ∈ T, I i ≠ ⊥)
    (hcop : (T : Set ι).Pairwise (fun i j => (I i).absNorm.Coprime (I j).absNorm)) :
    (coefficientLattice hn hm E (∏ i ∈ T, I i)).toAddSubgroup.index =
      ∏ i ∈ T, (coefficientLattice hn hm E (I i)).toAddSubgroup.index := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact Nat.eq_one_of_dvd_one (by simpa only [map_one] using coefficient_index_dvd_norm hn hm E 1)
  | @insert i S hi ih =>
    have hS (j) (hj : j ∈ S) : I j ≠ ⊥ := hI j (mem_insert_of_mem hj)
    have hnz : ∏ j ∈ S, I j ≠ ⊥ := prod_ne_zero_iff.mpr hS
    have hc : (I i).absNorm.Coprime (Ideal.absNorm (∏ j ∈ S, I j)) := by
      rw [map_prod,Nat.coprime_prod_right_iff]
      exact fun j hj => hcop (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    rw [prod_insert hi,prod_insert hi,coefficient_index_mul hn hm E (hI _ (mem_insert_self ..)) hnz hc,
      ih hS (fun a ha b hb => hcop (mem_insert_of_mem ha) (mem_insert_of_mem hb))]

variable {p : ℕ} [hp : Fact p.Prime]

private theorem linear_generator {ω : 𝓞 K} (hgood : ¬ p ∣ NumberField.RingOfIntegers.exponent ω)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (hP : P.val.absNorm = p) :
    ∃ c : ℤ, P.val = Ideal.span {(p : 𝓞 K), ω + c} := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hgood
  have hdeg : (e P).val.natDegree = 1 := by
    rw [← NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hgood P]
    apply Nat.pow_right_injective hp.out.two_le
    change p ^ P.val.inertiaDeg ℤ = p^1
    rw [Ideal.pow_inertiaDeg p P.val,hP,pow_one]
  have hm := (NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mp (e P).property).2.1
  obtain ⟨c,hc⟩ := ZMod.intCast_surjective ((e P).val.coeff 0)
  let F := X + C c
  have hf : F.map (Int.castRingHom (ZMod p)) = (e P).val := by
    unfold F
    rw [Polynomial.map_add, Polynomial.map_X,map_C]
    change X + C (c:ZMod p) = _
    rw [hc]
    exact (hm.eq_X_add_C hdeg).symm
  have hmem : F.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod ω p :=
    hf.symm ▸ (e P).property
  have h := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hgood hmem
  have heq : (⟨F.map (Int.castRingHom (ZMod p)),hmem⟩ : NumberField.RingOfIntegers.monicFactorsMod ω p) =
      e P := Subtype.ext hf
  rw [heq] at h
  refine ⟨c,?_⟩
  simpa only [e, Equiv.symm_apply_apply, F, map_add,aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom] using h

private theorem index_inf_prime {G : Type*} [AddCommGroup G] (A B : AddSubgroup G)
    (hA : A.index = p) (hB : B.index = p) (h : ¬ B ≤ A) : (A ⊓ B).index = p^2 := by
  have hd := AddSubgroup.relIndex_dvd_index_of_normal A B
  rw [hA] at hd
  have hi := ((Nat.dvd_prime hp.out).mp hd).resolve_left (AddSubgroup.relIndex_eq_one.not.mpr h)
  rw [AddSubgroup.index_inf, hi, hB, sq]

theorem index_pair (hm2 : 2 ≤ m) {ω : 𝓞 K} (hgood : ¬p ∣ NumberField.RingOfIntegers.exponent ω)
    (P Q : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (hne : P ≠ Q)
    (hP : P.val.absNorm = p) (hQ : Q.val.absNorm = p) :
    (idealResidues m ω (P.val*Q.val)).ker.index = p^2 := by
  let : (Ideal.span {(p:ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hneq : P.val ≠ Q.val := fun h => hne (Subtype.ext h)
  have hcop := Ideal.isCoprime_of_isMaximal hneq
  have hi (I : Ideal (𝓞 K)) (hI : I.absNorm = p) : (idealResidues m ω I).ker.index = p :=
    (index_squarefree (by omega) ω I (hI.symm ▸ hp.out.prime.squarefree)).trans hI
  rw [Ideal.mul_eq_inf_of_isCoprime hcop,kernel_inf]
  apply index_inf_prime _ _ (hi _ hP) (hi _ hQ)
  intro h
  obtain ⟨c,hc⟩ := linear_generator hgood Q hQ
  let z : ZVec m := Pi.single ⟨1,by omega⟩ 1 + Pi.single ⟨0,by omega⟩ c
  have he : evalCoeffs m ω z = ω + c := by
    rw [show z = _ + _ from rfl,map_add, eval_single,eval_single]
    simp
  have hq : z ∈ (idealResidues m ω Q.val).ker := by
    change Ideal.Quotient.mk _ (evalCoeffs m ω z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,he,hc]
    exact Ideal.subset_span (by simp)
  have hP₁ : ω + c ∈ P.val := he ▸ Ideal.Quotient.eq_zero_iff_mem.mp (h hq)
  have hP₀ : (p:𝓞 K) ∈ P.val := by simpa only [hP] using Ideal.absNorm_mem P.val
  apply hneq
  symm
  apply (Ideal.primesOver.isMaximal Q).eq_of_le (Ideal.primesOver.isMaximal P).ne_top
  rw [hc,Ideal.span_le]
  exact Set.insert_subset hP₀ (Set.singleton_subset_iff.mpr hP₁)

theorem coefficient_index_pair_away (hm2 : 2 ≤ m) (hgood : ¬p ∣ n*θ)
    (P Q : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (hne : P ≠ Q)
    (hP : P.val.absNorm = p) (hQ : Q.val.absNorm = p) :
    (coefficientLattice hn hm E (P.val*Q.val)).toAddSubgroup.index = p^2 := by
  change (modMap hn hm E (P.val*Q.val)).ker.index = _
  rw [modMap_eq_idealResidues]
  exact index_pair hm2 (prime_not_dvd_exponent_of_not_dvd_rad hn E hp.out hgood) P Q hne hP hQ

private theorem prime_over_norm (P : Ideal (𝓞 K)) (hP : P.absNorm = p) :
    P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) := by
  have hirr := Ideal.irreducible_of_irreducible_absNorm
    ((Nat.irreducible_iff_nat_prime P.absNorm).mpr (hP.symm ▸ hp.out))
  obtain ⟨Q,hQ,hq,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp.out P hP.symm.dvd
  have hmax := (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)).isMaximal
    (show P ≠ ⊥ from hirr.ne_zero)
  have he := hmax.eq_of_le hQ.ne_top (Ideal.le_of_dvd hdiv)
  exact ⟨hmax.isPrime,⟨by rw [he,hq]⟩⟩

theorem coefficient_index_distinct_pair (hm2 : 2 ≤ m) (hgood : ¬p ∣ n*θ)
    (P Q : Ideal (𝓞 K)) (hne : P ≠ Q) (hP : P.absNorm = p) (hQ : Q.absNorm = p) :
    (coefficientLattice hn hm E (P*Q)).toAddSubgroup.index = p^2 :=
  coefficient_index_pair_away hn hm E hm2 hgood ⟨P,prime_over_norm P hP⟩ ⟨Q,prime_over_norm Q hQ⟩
    (fun h => hne (congrArg Subtype.val h)) hP hQ

private theorem above_prod_ne_zero (T : Finset (Ideal (𝓞 K))) (hT : ∀ P ∈ T, P ∈ above K p) :
    (∏ P ∈ T, P) ≠ ⊥ :=
  prod_ne_zero_iff.mpr (fun P hP => Ideal.ne_bot_of_mem_primesOver
    (Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.out.ne_zero))
    ((mem_above K).mp (hT P hP)))

theorem coefficient_index_local_ge_prime (hm0 : 0 < m)
    (T : Finset (Ideal (𝓞 K))) (hT : ∀ P ∈ T, P ∈ above K p) (hne : T.Nonempty) :
    p ≤ (coefficientLattice hn hm E (∏ P ∈ T, P)).toAddSubgroup.index := by
  obtain ⟨P,hP⟩ := hne
  exact (coefficient_index_ge_prime hn hm E hm0 ⟨P,(mem_above K).mp (hT P hP)⟩).trans
    (coefficient_index_mono hn hm E (dvd_prod_of_mem id hP) (above_prod_ne_zero T hT))

theorem coefficient_index_local_ge_sq (hm2 : 2 ≤ m) (hgood : ¬p ∣ n*θ)
    (T : Finset (Ideal (𝓞 K))) (hT : ∀ P ∈ T, P ∈ above K p)
    (hbad : 2 ≤ T.card ∨ ∃ P ∈ T, P.absNorm ≠ p) :
    p^2 ≤ (coefficientLattice hn hm E (∏ P ∈ T, P)).toAddSubgroup.index := by
  have hne := above_prod_ne_zero T hT
  by_cases hh : ∃ P ∈ T, P.absNorm ≠ p
  · obtain ⟨P,hP,hPQ⟩ := hh
    exact (coefficient_index_sq_away hn hm E hm2 hgood ⟨P,(mem_above K).mp (hT P hP)⟩ hPQ).trans
      (coefficient_index_mono hn hm E (dvd_prod_of_mem id hP) hne)
  push Not at hh
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := one_lt_card.mp (hbad.resolve_right (by simpa using hh))
  have hd : P*Q ∣ ∏ R ∈ T, R := by
    have hsub : ({P,Q}:Finset _) ⊆ T := Finset.insert_subset hP (Finset.singleton_subset_iff.mpr hQ)
    simpa only [Finset.prod_pair hPQ,id_eq] using
      prod_dvd_prod_of_subset _ _ id hsub
  rw [← coefficient_index_distinct_pair hn hm E hm2 hgood P Q hPQ (hh P hP) (hh Q hQ)]
  exact coefficient_index_mono hn hm E hd hne

end MaynardProductLattice
