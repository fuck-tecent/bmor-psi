import Mathlib

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PiExponent.LocalAlgebra.GenericCombination
noncomputable section
namespace OAI
namespace PiExponentSiegel.W20
variable {K M I J : Type*} [Field K] [Infinite K]
  [AddCommGroup M] [Module K M] [Finite I]
theorem exists_linearCombination_avoiding_submodules
    (g : J → M) (P : I → Submodule K M)
    (h : ∀ i, ¬ Submodule.span K (Set.range g) ≤ P i) :
    ∃ c : J →₀ K, ∀ i, Finsupp.linearCombination K g c ∉ P i := by
  let bad : I → Submodule K (J →₀ K) :=
    fun i => (P i).comap (Finsupp.linearCombination K g)
  have hbad : ∀ i, bad i ≠ ⊤ := by
    intro i hi
    apply h i
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hc : Finsupp.single j (1 : K) ∈ bad i := by
      rw [hi]
      trivial
    change Finsupp.linearCombination K g (Finsupp.single j 1) ∈ P i at hc
    simpa using hc
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  exact ⟨c, hc⟩
variable {R : Type*} [CommRing R] [Algebra K R]
theorem exists_linearCombination_avoiding_ideals
    (g : J → R) (P : I → Ideal R)
    (h : ∀ i, ¬ Ideal.span (Set.range g) ≤ P i) :
    ∃ c : J →₀ K, ∀ i, Finsupp.linearCombination K g c ∉ P i := by
  apply exists_linearCombination_avoiding_submodules g
    (fun i => (P i).restrictScalars K)
  intro i hi
  apply h i
  apply Ideal.span_le.mpr
  intro x hx
  exact hi (Submodule.subset_span hx)
theorem exists_span_element_avoiding_ideals
    (g : J → R) (P : I → Ideal R)
    (h : ∀ i, ¬ Ideal.span (Set.range g) ≤ P i) :
    ∃ x ∈ Submodule.span K (Set.range g), ∀ i, x ∉ P i := by
  obtain ⟨c, hc⟩ := exists_linearCombination_avoiding_ideals (K := K) g P h
  refine ⟨Finsupp.linearCombination K g c, ?_, hc⟩
  rw [← Finsupp.range_linearCombination]
  exact ⟨c, rfl⟩
theorem exists_linearCombination_avoiding_primes_below_radical
    (g : J → R) (m : Ideal R)
    (hgen : (Ideal.span (Set.range g)).radical = m)
    (P : I → Ideal R) (hprime : ∀ i, (P i).IsPrime)
    (hbelow : ∀ i, P i < m) :
    ∃ c : J →₀ K, ∀ i, Finsupp.linearCombination K g c ∉ P i := by
  apply exists_linearCombination_avoiding_ideals g P
  intro i hle
  have hmle : m ≤ P i := by
    rw [← hgen]
    exact (hprime i).radical_le_iff.mpr hle
  exact (not_le_of_gt (hbelow i)) hmle
end PiExponentSiegel.W20
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.IsolatedIntersectionSteps
noncomputable section
namespace OAI
namespace PiExponentSiegel.W17.IsolatedIntersection
variable {R : Type*} [CommRing R]
theorem minimalPrime_over_parent_intersection {I P Q : Ideal R} {f : R}
    (hQ : Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes)
    (hIP : I ≤ P) (hPQ : P ≤ Q) :
    Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := by
  refine ⟨⟨hQ.1.1, sup_le hPQ (le_sup_right.trans hQ.1.2)⟩, ?_⟩
  intro S hS hSQ
  exact hQ.2 ⟨hS.1, sup_le (hIP.trans (le_sup_left.trans hS.2))
    (le_sup_right.trans hS.2)⟩ hSQ
theorem exists_minimalPrime_parent {I Q : Ideal R} {f : R}
    (hQ : Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    ∃ P ∈ I.minimalPrimes, P ≤ Q ∧
      Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := by
  let : Q.IsPrime := hQ.1.1
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQ.1.2)
  exact ⟨P, hP, hPQ, minimalPrime_over_parent_intersection hQ hP.1.2 hPQ⟩
theorem local_regular_avoids_retained_minimalPrime
    (I T : Ideal R) [T.IsPrime] {Q : Ideal R} {f : R}
    (hQ : Q ∈ I.minimalPrimes) (hQT : Q ≤ T)
    (hreg : IsSMulRegular
      (Localization.AtPrime T ⧸ I.map (algebraMap R (Localization.AtPrime T)))
      (algebraMap R (Localization.AtPrime T) f)) : f ∉ Q := by
  let L := Localization.AtPrime T
  let a : R →+* L := algebraMap R L
  have hd : Disjoint (T.primeCompl : Set R) (Q : Set R) := by
    apply Set.disjoint_left.mpr
    intro x hx hxQ
    exact (show x ∉ T from hx) (hQT hxQ)
  have hc : (Q.map a).comap a = Q :=
    IsLocalization.under_map_of_isPrime_disjoint T.primeCompl L hQ.1.1 hd
  have hm : Q.map a ∈ (I.map a).minimalPrimes := by
    rw [IsLocalization.minimalPrimes_map T.primeCompl L]
    change (Q.map a).comap a ∈ I.minimalPrimes
    rw [hc]
    exact hQ
  have hnot : a f ∉ Q.map a := hreg.notMem_of_mem_minimalPrimes
    (by simpa only [Ideal.annihilator_quotient] using hm)
  exact fun hf => hnot (Ideal.mem_map_of_mem a hf)
theorem exists_component_chain (J : ℕ → Ideal R)
    (hstep : ∀ i, J i ≤ J (i + 1)) (n : ℕ) (T : Ideal R)
    (hT : T ∈ (J n).minimalPrimes) :
    ∃ C : ℕ → Ideal R, C n = T ∧
      (∀ i ≤ n, C i ∈ (J i).minimalPrimes ∧ C i ≤ T) ∧
      (∀ i < n, C i ≤ C (i + 1)) := by
  classical
  induction n generalizing T with
  | zero =>
    refine ⟨fun _ => T, rfl, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨hT, le_rfl⟩
    · intro i hi
      omega
  | succ n ih =>
    let : T.IsPrime := hT.1.1
    obtain ⟨P, hP, hPT⟩ := Ideal.exists_minimalPrimes_le ((hstep n).trans hT.1.2)
    obtain ⟨C, hCn, hC, hmono⟩ := ih P hP
    let D : ℕ → Ideal R := fun i => if i ≤ n then C i else T
    refine ⟨D, by simp [D], ?_, ?_⟩
    · intro i hi
      by_cases hin : i ≤ n
      · have hx : C i ∈ (J i).minimalPrimes ∧ C i ≤ T :=
          ⟨(hC i hin).1, (hC i hin).2.trans hPT⟩
        simpa [D, hin] using hx
      · have heq : i = n + 1 := by omega
        subst i
        have hx : T ∈ (J (n + 1)).minimalPrimes ∧ T ≤ T := ⟨hT, le_rfl⟩
        simpa [D] using hx
    · intro i hi
      by_cases hin : i < n
      · have hi₁ : i ≤ n := by omega
        have hi₂ : i + 1 ≤ n := by omega
        simpa [D, hi₁, hi₂] using hmono i hin
      · have heq : i = n := by omega
        subst i
        simpa [D, hCn] using hPT
theorem exists_proper_component_chain
    (J : ℕ → Ideal R) (f : ℕ → R)
    (hstep : ∀ i, J (i + 1) = J i ⊔ Ideal.span {f i})
    (n : ℕ) (T : Ideal R) [T.IsPrime]
    (hT : T ∈ (J n).minimalPrimes)
    (hreg : ∀ i < n, IsSMulRegular
      (Localization.AtPrime T ⧸ (J i).map (algebraMap R (Localization.AtPrime T)))
      (algebraMap R (Localization.AtPrime T) (f i))) :
    ∃ C : ℕ → Ideal R, C n = T ∧
      (∀ i ≤ n, C i ∈ (J i).minimalPrimes ∧ C i ≤ T) ∧
      (∀ i < n, f i ∉ C i ∧ C i < C (i + 1) ∧
        C (i + 1) ∈ (C i ⊔ Ideal.span {f i}).minimalPrimes) := by
  have hmono : ∀ i, J i ≤ J (i + 1) := by
    intro i
    rw [hstep]
    exact le_sup_left
  obtain ⟨C, hCn, hC, hCC⟩ := exists_component_chain J hmono n T hT
  refine ⟨C, hCn, hC, ?_⟩
  intro i hi
  have hi₁ : i ≤ n := Nat.le_of_lt hi
  have hi₂ : i + 1 ≤ n := hi
  have hnot := local_regular_avoids_retained_minimalPrime (J i) T
    (hC i hi₁).1 (hC i hi₁).2 (hreg i hi)
  have hnext : C (i + 1) ∈ (J i ⊔ Ideal.span {f i}).minimalPrimes := by
    rw [← hstep]
    exact (hC (i + 1) hi₂).1
  have hmin := minimalPrime_over_parent_intersection hnext (hC i hi₁).1.1.2 (hCC i hi)
  refine ⟨hnot, lt_of_le_of_ne (hCC i hi) ?_, hmin⟩
  intro heq
  apply hnot
  rw [heq]
  exact hnext.1.2 ((show Ideal.span {f i} ≤ J i ⊔ Ideal.span {f i} from
    le_sup_right) (Ideal.subset_span (Set.mem_singleton _)))
theorem completeIdeal_not_le_proper_parent {J T P : Ideal R}
    (hT : T ∈ J.minimalPrimes) (hP : P.IsPrime) (hPT : P < T) : ¬ J ≤ P := by
  intro hJP
  exact (not_le_of_gt hPT) (hT.2 ⟨hP, hJP⟩ hPT.le)
variable {K ι τ : Type*} [Field K] [Infinite K] [Algebra K R] [Finite ι]
theorem exists_generatorCombination_avoiding_parents
    (g : τ → R) (T : Ideal R)
    (hT : T ∈ (Ideal.span (Set.range g)).minimalPrimes)
    (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime) (hPT : ∀ i, P i < T) :
    ∃ c : τ →₀ K, ∀ i, Finsupp.linearCombination K g c ∉ P i := by
  apply PiExponentSiegel.W20.exists_linearCombination_avoiding_ideals g P
  exact fun i => completeIdeal_not_le_proper_parent hT (hP i) (hPT i)
end PiExponentSiegel.W17.IsolatedIntersection
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.FiniteFreeResolutionExt
noncomputable section
namespace OAI
noncomputable section
universe w v u
namespace PiExponentSiegelAux.W31
open Module
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open HomologicalComplex
section General
variable {C : Type u} [Category.{v} C] [Abelian C]
def projectiveResolutionOfExact (P : ChainComplex C ℕ) (M : C)
    (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0)
    (hzero : (ShortComplex.mk (P.d 1 0) ε hε).Exact)
    (hepi : Epi ε) (hexact : ∀ n : ℕ, P.ExactAt (n + 1))
    (hproj : ∀ n : ℕ, CategoryTheory.Projective (P.X n)) :
    CategoryTheory.ProjectiveResolution M where
  complex := P
  projective := hproj
  π := (ChainComplex.toSingle₀Equiv P M).symm ⟨ε, hε⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros' _ (by simp <;> rfl) (by simp <;> rfl)
          (by simp <;> rfl)]
      simpa [ChainComplex.toSingle₀Equiv] using! And.intro hzero hepi
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      exact hexact n⟩
theorem projectiveResolutionOfExact_complex (P : ChainComplex C ℕ) (M : C)
    (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0)
    (hzero : (ShortComplex.mk (P.d 1 0) ε hε).Exact)
    (hepi : Epi ε) (hexact : ∀ n : ℕ, P.ExactAt (n + 1))
    (hproj : ∀ n : ℕ, CategoryTheory.Projective (P.X n)) :
    (projectiveResolutionOfExact P M ε hε hzero hepi hexact hproj).complex = P := rfl
variable [HasExt.{w} C]
def resolutionExtAddEquiv (M Y : C) (P : ProjectiveResolution M) (n : ℕ) :
    Ext M Y n ≃+
      CochainComplex.HomComplex.CohomologyClass P.cochainComplex
        ((CochainComplex.singleFunctor C 0).obj Y) n :=
  P.extAddEquivCohomologyClass
theorem ext_subsingleton_iff_cocycles_are_boundaries
    (M Y : C) (P : ProjectiveResolution M) (n : ℕ) :
    Subsingleton (Ext M Y (n + 1)) ↔
      ∀ (f : P.complex.X (n + 1) ⟶ Y),
        P.complex.d (n + 2) (n + 1) ≫ f = 0 →
        ∃ g : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ g = f := by
  constructor
  · intro h f hf
    exact (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).mp
      (h.elim _ 0)
  · intro h
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (n + 2) rfl
    exact (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).mpr (h f hf)
theorem ext_subsingleton_of_isZero_resolution_term
    (M Y : C) (P : ProjectiveResolution M) (n : ℕ)
    (hterm : IsZero (P.complex.X n)) : Subsingleton (Ext M Y n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (n + 1) rfl
  have hfzero : f = 0 := hterm.eq_of_src f 0
  subst f
  exact P.extMk_zero (n + 1) rfl
end General
variable {R : Type u} [CommRing R]
theorem module_exactAt_succ_of_range_eq_ker (P : ChainComplex (ModuleCat.{u} R) ℕ)
    (n : ℕ)
    (h : LinearMap.range (P.d (n + 2) (n + 1)).hom =
      LinearMap.ker (P.d (n + 1) n).hom) : P.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact h
def finiteFreeResolutionOfExact (P : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0)
    (hzero : LinearMap.range (P.d 1 0).hom = LinearMap.ker ε.hom)
    (hepi : Function.Surjective ε.hom)
    (hexact : ∀ n : ℕ, LinearMap.range (P.d (n + 2) (n + 1)).hom =
      LinearMap.ker (P.d (n + 1) n).hom)
    (rank : ℕ → ℕ) (basis : ∀ n : ℕ, Basis (Fin (rank n)) R (P.X n)) :
    ProjectiveResolution M :=
  projectiveResolutionOfExact P M ε hε
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hzero)
    ((ModuleCat.epi_iff_surjective ε).mpr hepi)
    (fun n => module_exactAt_succ_of_range_eq_ker P n (hexact n))
    (fun n => ModuleCat.projective_of_free (basis n))
def moduleFreeResolutionOfExact (P : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0)
    (hzero : LinearMap.range (P.d 1 0).hom = LinearMap.ker ε.hom)
    (hepi : Function.Surjective ε.hom)
    (hexact : ∀ n : ℕ, LinearMap.range (P.d (n + 2) (n + 1)).hom =
      LinearMap.ker (P.d (n + 1) n).hom)
    (hfree : ∀ n : ℕ, Module.Free R (P.X n)) : ProjectiveResolution M :=
  projectiveResolutionOfExact P M ε hε
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hzero)
    ((ModuleCat.epi_iff_surjective ε).mpr hepi)
    (fun n => module_exactAt_succ_of_range_eq_ker P n (hexact n))
    (fun n => by
      let := hfree n
      exact ModuleCat.projective_of_free (Module.Free.chooseBasis R (P.X n)))
end PiExponentSiegelAux.W31
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceQuotientTail
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.RegularSequenceQuotientTail
open RingTheory.Sequence
open scoped Pointwise
variable {R : Type*} [CommRing R]
theorem principal_image_eq_scalar_top (I : Ideal R) (r : R) :
    Submodule.map I.mkQ (Ideal.span ({r} : Set R)) = r • (⊤ : Submodule R (R ⧸ I)) := by
  have h : r • (⊤ : Ideal R) = Ideal.span ({r} : Set R) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  rw [← h, Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ]
def quotientTailEquiv (I : Ideal R) (r : R) :
    QuotSMulTop r (R ⧸ I) ≃ₗ[R] R ⧸ (I ⊔ Ideal.span ({r} : Set R)) :=
  (Submodule.quotEquivOfEq _ _ (principal_image_eq_scalar_top I r).symm).trans
    (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span ({r} : Set R)))
@[simp] theorem quotientTailEquiv_mk (I : Ideal R) (r a : R) :
    quotientTailEquiv I r (Submodule.Quotient.mk (Ideal.Quotient.mk I a)) =
      Ideal.Quotient.mk (I ⊔ Ideal.span ({r} : Set R)) a := rfl
theorem regular_quotient_cons_iff (I : Ideal R) (r : R) (rs : List R) :
    IsRegular (R ⧸ I) (r :: rs) ↔
      IsSMulRegular (R ⧸ I) r ∧
        IsRegular (R ⧸ (I ⊔ Ideal.span ({r} : Set R))) rs := by
  rw [isRegular_cons_iff]
  exact and_congr_right' ((quotientTailEquiv I r).isRegular_congr rs)
theorem regular_quotient_tail (I : Ideal R) (r : R) (rs : List R)
    (h : IsRegular (R ⧸ I) (r :: rs)) :
    IsRegular (R ⧸ (I ⊔ Ideal.span ({r} : Set R))) rs :=
  ((regular_quotient_cons_iff I r rs).mp h).2
theorem weaklyRegular_quotient_tail (I : Ideal R) (r : R) (rs : List R)
    (h : IsWeaklyRegular (R ⧸ I) (r :: rs)) :
    IsWeaklyRegular (R ⧸ (I ⊔ Ideal.span ({r} : Set R))) rs := by
  exact ((quotientTailEquiv I r).isWeaklyRegular_congr rs).mp
    ((isWeaklyRegular_cons_iff (R ⧸ I) r rs).mp h).2
theorem regular_map_quotient_iff (I : Ideal R) (rs : List R) :
    IsRegular (R ⧸ I) (rs.map (Ideal.Quotient.mk I)) ↔
      IsRegular (R ⧸ I) rs := by
  symm
  apply (AddEquiv.refl (R ⧸ I)).isRegular_congr
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro a _ z
  induction z using Submodule.Quotient.induction_on with
  | H z => rfl
theorem regular_mapped_quotient_tail (I : Ideal R) (r : R) (rs : List R)
    (h : IsRegular (R ⧸ I) ((r :: rs).map (Ideal.Quotient.mk I))) :
    IsRegular (R ⧸ (I ⊔ Ideal.span ({r} : Set R)))
      (rs.map (Ideal.Quotient.mk (I ⊔ Ideal.span ({r} : Set R)))) := by
  apply (regular_map_quotient_iff _ _).mpr
  exact regular_quotient_tail I r rs ((regular_map_quotient_iff I (r :: rs)).mp h)
end PiExponentJets.RegularSequenceQuotientTail
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.WeightedBezout
noncomputable section
namespace OAI
namespace PiExponent.WeightedBezout
open scoped BigOperators
variable {k σ τ : Type*} [Field k]
noncomputable def translatedPowerSubstitution (w : σ → ℕ) (a : σ → k) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i ^ w i)
@[simp] theorem translatedPowerSubstitution_X (w : σ → ℕ) (a : σ → k) (i : σ) :
    translatedPowerSubstitution w a (MvPolynomial.X i) =
      MvPolynomial.C (a i) + MvPolynomial.X i ^ w i := by
  simp [translatedPowerSubstitution]
@[simp] theorem translatedPowerSubstitution_C (w : σ → ℕ) (a : σ → k) (c : k) :
    translatedPowerSubstitution w a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [translatedPowerSubstitution]
theorem totalDegree_aeval_monomial_le (w : σ → ℕ) (g : σ → MvPolynomial τ k)
    (hg : ∀ i, (g i).totalDegree ≤ w i) (d : σ →₀ ℕ) (c : k) :
    (MvPolynomial.aeval g (MvPolynomial.monomial d c)).totalDegree ≤
      Finsupp.weight w d := by
  classical
  rw [MvPolynomial.aeval_monomial]
  calc
    _ ≤ (MvPolynomial.C c).totalDegree +
        (d.prod fun i e => g i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i ∈ d.support, d i * w i := by
      simp only [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
      apply (MvPolynomial.totalDegree_finsetProd _ _).trans
      exact Finset.sum_le_sum (fun i hi => (MvPolynomial.totalDegree_pow (g i) (d i)).trans
        (Nat.mul_le_mul_left (d i) (hg i)))
    _ = _ := by simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
theorem totalDegree_aeval_le_weighted (w : σ → ℕ) (g : σ → MvPolynomial τ k)
    (hg : ∀ i, (g i).totalDegree ≤ w i) (p : MvPolynomial σ k) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.weightedTotalDegree w := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro d hd
  exact (totalDegree_aeval_monomial_le w g hg d (p.coeff d)).trans
    (MvPolynomial.le_weightedTotalDegree w hd)
theorem translatedPowerSubstitution_totalDegree (w : σ → ℕ) (a : σ → k)
    (p : MvPolynomial σ k) :
    (translatedPowerSubstitution w a p).totalDegree ≤ p.weightedTotalDegree w := by
  apply totalDegree_aeval_le_weighted
  intro i
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
noncomputable def translation (a : σ → k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i)
theorem translatedPowerSubstitution_factor (w : σ → ℕ) (a : σ → k) :
    translatedPowerSubstitution w a =
      (MvPolynomial.aeval (fun i => MvPolynomial.X i ^ w i)).comp (translation a) := by
  ext i
  simp [translatedPowerSubstitution, translation]
noncomputable def translationEquiv (a : σ → k) : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (translation a) (translation (-a))
    (by ext i; simp [translation])
    (by ext i; simp [translation])
noncomputable def pointIdeal (a : σ → k) : Ideal (MvPolynomial σ k) :=
  RingHom.ker (MvPolynomial.aeval a).toRingHom
instance pointIdeal_isMaximal (a : σ → k) : (pointIdeal a).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨MvPolynomial.C c, by simp⟩
@[simp] theorem mem_pointIdeal (a : σ → k) (p : MvPolynomial σ k) :
    p ∈ pointIdeal a ↔ MvPolynomial.aeval a p = 0 := Iff.rfl
theorem pointIdeal_eq_span (a : σ → k) :
    pointIdeal a = Ideal.span (Set.range (fun i =>
      MvPolynomial.X i - MvPolynomial.C (a i))) := by
  let J : Ideal (MvPolynomial σ k) := Ideal.span (Set.range (fun i =>
    MvPolynomial.X i - MvPolynomial.C (a i)))
  have hJ : J ≤ pointIdeal a := by
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    simp
  apply le_antisymm _ hJ
  have heval : Ideal.Quotient.mk J =
      ((Ideal.Quotient.mk J).comp MvPolynomial.C).comp (MvPolynomial.aeval a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i, rfl⟩
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [heval]
  simp only [RingHom.comp_apply]
  change (Ideal.Quotient.mk J) (MvPolynomial.C (MvPolynomial.aeval a p)) = 0
  rw [(mem_pointIdeal a p).mp hp, map_zero, map_zero]
theorem translatedPowerSubstitution_eval_origin (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    (MvPolynomial.aeval (0 : σ → k)).comp (translatedPowerSubstitution w a) =
      MvPolynomial.aeval a := by
  ext i
  simp [translatedPowerSubstitution, zero_pow (hw i).ne']
theorem translatedPowerSubstitution_comap_origin (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    (pointIdeal (0 : σ → k)).comap (translatedPowerSubstitution w a).toRingHom =
      pointIdeal a := by
  ext p
  change MvPolynomial.aeval (0 : σ → k) (translatedPowerSubstitution w a p) = 0 ↔ _
  have h := congrArg (fun f : MvPolynomial σ k →ₐ[k] k => f p)
    (translatedPowerSubstitution_eval_origin w a hw)
  change MvPolynomial.aeval (0 : σ → k) (translatedPowerSubstitution w a p) =
    MvPolynomial.aeval a p at h
  rw [h]
  rfl
theorem prime_over_pointIdeal_eq_origin (w : σ → ℕ) (a : σ → k)
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQ : pointIdeal a ≤ Q.comap (translatedPowerSubstitution w a).toRingHom) :
    Q = pointIdeal (0 : σ → k) := by
  have hle : pointIdeal (0 : σ → k) ≤ Q := by
    rw [pointIdeal_eq_span]
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    have hi : MvPolynomial.X i - MvPolynomial.C (a i) ∈ pointIdeal a := by simp
    have hp := hQ hi
    change translatedPowerSubstitution w a (MvPolynomial.X i - MvPolynomial.C (a i)) ∈ Q at hp
    have hpow : MvPolynomial.X i ^ w i ∈ Q := by
      simpa only [map_sub, translatedPowerSubstitution_X, translatedPowerSubstitution_C,
        (add_sub_cancel_left)] using hp
    change MvPolynomial.X i - MvPolynomial.C (0 : k) ∈ Q
    rw [MvPolynomial.C_0, sub_zero]
    exact (inferInstance : Q.IsPrime).mem_of_pow_mem (w i) hpow
  exact ((inferInstance : (pointIdeal (0 : σ → k)).IsMaximal).eq_of_le
    (inferInstance : Q.IsPrime).ne_top hle).symm
theorem pointIdeal_map_translatedPowerSubstitution (w : σ → ℕ) (a : σ → k) :
    (pointIdeal a).map (translatedPowerSubstitution w a).toRingHom =
      Ideal.span (Set.range (fun i => (MvPolynomial.X i : MvPolynomial σ k) ^ w i)) := by
  rw [pointIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  change translatedPowerSubstitution w a (MvPolynomial.X i - MvPolynomial.C (a i)) = _
  simp
theorem translatedPowerSubstitution_totalDegree_real (w : σ → ℕ) (a : σ → k)
    (ρ : σ → ℝ) (M N : ℝ) (hM : 0 ≤ M) (hMN : 0 ≤ M * N)
    (hw : ∀ i, (w i : ℝ) = M * ρ i) (p : MvPolynomial σ k)
    (hp : ∀ d ∈ p.support, (∑ i ∈ d.support, (d i : ℝ) * ρ i) ≤ N) :
    ((translatedPowerSubstitution w a p).totalDegree : ℝ) ≤ M * N := by
  have hb : p.weightedTotalDegree w ≤ ⌊M * N⌋₊ := by
    apply Finset.sup_le
    intro d hd
    apply (Nat.le_floor_iff hMN).mpr
    calc
      (Finsupp.weight w d : ℝ) = M * ∑ i ∈ d.support, (d i : ℝ) * ρ i := by
        rw [Finsupp.weight_apply]
        simp only [Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
        simp_rw [hw]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ M * N := mul_le_mul_of_nonneg_left (hp d hd) hM
  have hd := (translatedPowerSubstitution_totalDegree w a p).trans hb
  exact (Nat.cast_le.mpr hd).trans (Nat.floor_le hMN)
theorem origin_minimalPrimes_map (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) (I : Ideal (MvPolynomial σ k))
    (hI : pointIdeal a ∈ I.minimalPrimes) :
    pointIdeal (0 : σ → k) ∈
      (I.map (translatedPowerSubstitution w a).toRingHom).minimalPrimes := by
  let φ := (translatedPowerSubstitution w a).toRingHom
  have hc : (pointIdeal (0 : σ → k)).comap φ = pointIdeal a :=
    translatedPowerSubstitution_comap_origin w a hw
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    rw [hc]
    exact hI.1.2
  · intro Q hQ hQle
    let : Q.IsPrime := hQ.1
    have hIQ : I ≤ Q.comap φ := Ideal.map_le_iff_le_comap.mp hQ.2
    have hQP : Q.comap φ ≤ pointIdeal a := by
      rw [← hc]
      exact Ideal.comap_mono hQle
    have hPQ : pointIdeal a ≤ Q.comap φ := hI.2 ⟨inferInstance, hIQ⟩ hQP
    have heq := prime_over_pointIdeal_eq_origin w a Q hPQ
    exact heq.symm.le
end PiExponent.WeightedBezout
end OAI
end

-- OAI.RingTheory.Multiplicity.FiniteComplexTopInclusion
noncomputable section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory CategoryTheory.Limits
open scoped ENNReal ZeroObject
namespace Lech
section
section
universe u
variable {R : Type u} [CommRing R]
def powerTorsion (I : Ideal R) : ObjectProperty (ModuleCat.{u} R) :=
  fun M => ∃ n : ℕ, I ^ n ≤ Module.annihilator R M
lemma powerTorsion_zero (I : Ideal R) {M : ModuleCat.{u} R} (hM : IsZero M) :
    powerTorsion I M := by
  have := ModuleCat.isZero_iff_subsingleton.mp hM
  exact ⟨0, by simp [Module.annihilator_eq_top_iff.mpr ‹Subsingleton M›]⟩
lemma powerTorsion_mono (I : Ideal R) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) [Mono f] (hN : powerTorsion I N) : powerTorsion I M := by
  obtain ⟨n, hn⟩ := hN
  exact ⟨n, hn.trans (f.hom.annihilator_le_of_injective
    ((ModuleCat.mono_iff_injective f).mp inferInstance))⟩
lemma powerTorsion_epi (I : Ideal R) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) [Epi f] (hM : powerTorsion I M) : powerTorsion I N := by
  obtain ⟨n, hn⟩ := hM
  exact ⟨n, hn.trans (f.hom.annihilator_le_of_surjective
    ((ModuleCat.epi_iff_surjective f).mp inferInstance))⟩
lemma powerTorsion_extension (I : Ideal R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.Exact) (h₁ : powerTorsion I S.X₁) (h₃ : powerTorsion I S.X₃) :
    powerTorsion I S.X₂ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₃
  refine ⟨a + b, ?_⟩
  rw [pow_add, Ideal.mul_le]
  intro r hr s hs
  rw [Module.mem_annihilator]
  intro x
  have hx : S.g (s • x) = 0 := by
    rw [map_smul]
    exact Module.mem_annihilator.mp (hb hs) _
  obtain ⟨y, hy⟩ := (S.moduleCat_exact_iff.mp hS) _ hx
  rw [mul_smul, ← hy, ← map_smul, Module.mem_annihilator.mp (ha hr) y, map_zero]
instance powerTorsion_serre (I : Ideal R) : (powerTorsion I).IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, powerTorsion_zero I (isZero_zero _)⟩
  prop_of_mono f _ h := powerTorsion_mono I f h
  prop_of_epi f _ h := powerTorsion_epi I f h
  prop_X₂_of_shortExact h h₁ h₃ := powerTorsion_extension I h.exact h₁ h₃
structure TorsionLength (I : Ideal R) where
  value : ModuleCat.{u} R → ℝ≥0∞
  zero : ∀ {M}, IsZero M → value M = 0
  additive : ∀ {S : ShortComplex (ModuleCat.{u} R)}, S.ShortExact →
    powerTorsion I S.X₂ → value S.X₂ = value S.X₁ + value S.X₃
namespace TorsionLength
variable {I : Ideal R} (ℓ : TorsionLength I)
lemma le_of_mono {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f]
    (hN : powerTorsion I N) : ℓ.value M ≤ ℓ.value N := by
  have hS : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f
      mono_f := (inferInstance : Mono f) }
  have h := ℓ.additive hS hN
  exact h.symm ▸ le_add_right le_rfl
lemma le_of_epi {M N : ModuleCat.{u} R} (f : M ⟶ N) [Epi f]
    (hM : powerTorsion I M) : ℓ.value N ≤ ℓ.value M := by
  have hS : (ShortComplex.kernelSequence f).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact f
      epi_g := (inferInstance : Epi f) }
  have h := ℓ.additive hS hM
  exact h.symm ▸ le_add_left le_rfl
def zeroClass : ObjectProperty (ModuleCat.{u} R) :=
  fun M => powerTorsion I M ∧ ℓ.value M = 0
def finiteClass : ObjectProperty (ModuleCat.{u} R) :=
  fun M => powerTorsion I M ∧ ℓ.value M ≠ ⊤
instance zeroClass_serre : ℓ.zeroClass.IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, powerTorsion_zero I (isZero_zero _),
    ℓ.zero (isZero_zero _)⟩
  prop_of_mono f _ h := ⟨powerTorsion_mono I f h.1,
    le_antisymm ((ℓ.le_of_mono f h.1).trans_eq h.2) bot_le⟩
  prop_of_epi f _ h := ⟨powerTorsion_epi I f h.1,
    le_antisymm ((ℓ.le_of_epi f h.1).trans_eq h.2) bot_le⟩
  prop_X₂_of_shortExact h h₁ h₃ := by
    have h₂ := powerTorsion_extension I h.exact h₁.1 h₃.1
    exact ⟨h₂, by rw [ℓ.additive h h₂, h₁.2, h₃.2, zero_add]⟩
instance finiteClass_serre : ℓ.finiteClass.IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, powerTorsion_zero I (isZero_zero _),
    by rw [ℓ.zero (isZero_zero _)]; exact ENNReal.zero_ne_top⟩
  prop_of_mono f _ h := ⟨powerTorsion_mono I f h.1,
    ne_top_of_le_ne_top h.2 (ℓ.le_of_mono f h.1)⟩
  prop_of_epi f _ h := ⟨powerTorsion_epi I f h.1,
    ne_top_of_le_ne_top h.2 (ℓ.le_of_epi f h.1)⟩
  prop_X₂_of_shortExact h h₁ h₃ := by
    have h₂ := powerTorsion_extension I h.exact h₁.1 h₃.1
    exact ⟨h₂, by rw [ℓ.additive h h₂]; exact ENNReal.add_ne_top.mpr ⟨h₁.2, h₃.2⟩⟩
end TorsionLength
end
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
lemma imageMap_isoModSerre (P : ObjectProperty C) [P.IsSerreClass]
    {f g : Arrow C} (φ : f ⟶ g)
    (h₁ : P.isoModSerre φ.left) (h₂ : P.isoModSerre φ.right) :
    P.isoModSerre (image.map φ) := by
  constructor
  · have h := P.monoModSerre.comp_mem (image.ι f.hom) φ.right
      (P.monoModSerre_of_mono _) h₂.1
    rw [← image.map_ι φ] at h
    exact P.prop_of_mono
      (kernel.map (image.map φ) (image.map φ ≫ image.ι g.hom)
        (𝟙 _) (image.ι g.hom) (by simp)) h
  · have h := P.epiModSerre.comp_mem φ.left (factorThruImage g.hom)
      h₁.2 (P.epiModSerre_of_epi _)
    rw [← image.factor_map φ] at h
    exact P.prop_of_epi
      (cokernel.map (factorThruImage f.hom ≫ image.map φ) (image.map φ)
        (factorThruImage f.hom) (𝟙 _) (by simp)) h
variable {R : Type u} [CommRing R] {I : Ideal R}
namespace TorsionLength
variable (ℓ : TorsionLength I)
lemma eq_of_iso {M N : ModuleCat.{u} R} (e : M ≅ N)
    (hM : powerTorsion I M) (hN : powerTorsion I N) : ℓ.value M = ℓ.value N :=
  le_antisymm (ℓ.le_of_mono e.hom hN) (ℓ.le_of_mono e.inv hM)
lemma eq_of_isoModSerre {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hM : powerTorsion I M) (hN : powerTorsion I N)
    (hf : ℓ.zeroClass.isoModSerre f) : ℓ.value M = ℓ.value N := by
  have h₁ : (ShortComplex.kernelSequence (Abelian.factorThruImage f)).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact _
      epi_g := (inferInstance : Epi (Abelian.factorThruImage f)) }
  have h₂ : (ShortComplex.cokernelSequence (Abelian.image.ι f)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := (inferInstance : Mono (Abelian.image.ι f)) }
  have e₁ := ℓ.additive h₁ hM
  have e₂ := ℓ.additive h₂ hN
  have hker := hf.1.isoModSerre_factorThruImage.1.2
  have hcoker := hf.2.isoModSerre_image_ι.2.2
  dsimp only [ShortComplex.kernelSequence, ShortComplex.cokernelSequence] at e₁ e₂
  rw [hker, zero_add] at e₁
  rw [hcoker, add_zero] at e₂
  exact e₁.trans e₂.symm
lemma image_value_eq {f g : Arrow (ModuleCat.{u} R)} (φ : f ⟶ g)
    (h₁ : ℓ.zeroClass.isoModSerre φ.left) (h₂ : ℓ.zeroClass.isoModSerre φ.right)
    (hMf : powerTorsion I f.right) (hMg : powerTorsion I g.right) :
    ℓ.value (image f.hom) = ℓ.value (image g.hom) :=
  ℓ.eq_of_isoModSerre (image.map φ)
    (powerTorsion_mono I (image.ι f.hom) hMf)
    (powerTorsion_mono I (image.ι g.hom) hMg)
    (imageMap_isoModSerre ℓ.zeroClass φ h₁ h₂)
end TorsionLength
end
universe u
variable {R : Type u} [CommRing R] {I : Ideal R}
lemma powerTorsion_prod {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    (hM : powerTorsion I (ModuleCat.of R M)) (hN : powerTorsion I (ModuleCat.of R N)) :
    powerTorsion I (ModuleCat.of R (M × N)) := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨b, hb⟩ := hN
  refine ⟨max a b, ?_⟩
  intro r hr
  rw [Module.mem_annihilator]
  intro x
  ext
  · exact Module.mem_annihilator.mp (ha (Ideal.pow_le_pow_right (le_max_left a b) hr)) x.1
  · exact Module.mem_annihilator.mp (hb (Ideal.pow_le_pow_right (le_max_right a b) hr)) x.2
lemma powerTorsion_pi {M : Type u} [AddCommGroup M] [Module R M] (ι : Type u)
    (hM : powerTorsion I (ModuleCat.of R M)) :
    powerTorsion I (ModuleCat.of R (ι → M)) := by
  obtain ⟨a, ha⟩ := hM
  refine ⟨a, ?_⟩
  intro r hr
  rw [Module.mem_annihilator]
  intro x
  ext i
  exact Module.mem_annihilator.mp (ha hr) (x i)
lemma powerTorsion_fin {M : Type u} [AddCommGroup M] [Module R M] (n : ℕ)
    (hM : powerTorsion I (ModuleCat.of R M)) :
    powerTorsion I (ModuleCat.of R (Fin n → M)) := by
  obtain ⟨a, ha⟩ := hM
  refine ⟨a, ?_⟩
  intro r hr
  rw [Module.mem_annihilator]
  intro x
  ext i
  exact Module.mem_annihilator.mp (ha hr) (x i)
namespace TorsionLength
variable (ℓ : TorsionLength I)
lemma additive_linear {M N P : Type u} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (he : Function.Exact f g)
    (ht : powerTorsion I (ModuleCat.of R N)) :
    ℓ.value (ModuleCat.of R N) =
      ℓ.value (ModuleCat.of R M) + ℓ.value (ModuleCat.of R P) := by
  let S := ShortComplex.moduleCatMk f g (LinearMap.range_le_ker_iff.mp
    ((LinearMap.exact_iff.mp he).symm.le))
  have hS : S.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr he
      mono_f := (ModuleCat.mono_iff_injective _).mpr hf
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }
  exact ℓ.additive hS ht
lemma value_prod {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    (hM : powerTorsion I (ModuleCat.of R M)) (hN : powerTorsion I (ModuleCat.of R N)) :
    ℓ.value (ModuleCat.of R (M × N)) =
      ℓ.value (ModuleCat.of R M) + ℓ.value (ModuleCat.of R N) := by
  apply ℓ.additive_linear (LinearMap.inl R M N) (LinearMap.snd R M N)
  · intro x y h
    exact congrArg Prod.fst h
  · intro n
    exact ⟨(0, n), rfl⟩
  · intro ⟨m, n⟩
    simp only [LinearMap.snd_apply]
    constructor
    · intro hn
      exact ⟨m, by simp [hn]⟩
    · rintro ⟨x, hx⟩
      exact (congrArg Prod.snd hx).symm
  · exact powerTorsion_prod hM hN
lemma value_linearEquiv {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N)
    (hN : powerTorsion I (ModuleCat.of R N)) :
    ℓ.value (ModuleCat.of R M) = ℓ.value (ModuleCat.of R N) := by
  let e' := e.toModuleIso
  exact ℓ.eq_of_iso e' ((powerTorsion I).prop_of_iso e'.symm hN) hN
lemma value_fin {M : Type u} [AddCommGroup M] [Module R M]
    (hM : powerTorsion I (ModuleCat.of R M)) (n : ℕ) :
    ℓ.value (ModuleCat.of R (Fin n → M)) = n • ℓ.value (ModuleCat.of R M) := by
  induction n with
  | zero =>
    rw [ℓ.zero (ModuleCat.isZero_iff_subsingleton.mpr inferInstance), zero_nsmul]
  | succ n ih =>
    let e : (Fin (n + 1) → M) ≃ₗ[R] M × (Fin n → M) :=
      (LinearEquiv.piCongrLeft R (fun _ : Option (Fin n) => M) (finSuccEquiv n)) ≪≫ₗ
        LinearEquiv.piOptionEquivProd R
    rw [ℓ.value_linearEquiv e (powerTorsion_prod hM (powerTorsion_fin _ hM)),
      ℓ.value_prod hM (powerTorsion_fin _ hM), ih, succ_nsmul, add_comm]
lemma value_fintype {M : Type u} [AddCommGroup M] [Module R M]
    (hM : powerTorsion I (ModuleCat.of R M)) (ι : Type u) [Fintype ι] :
    ℓ.value (ModuleCat.of R (ι → M)) = Fintype.card ι • ℓ.value (ModuleCat.of R M) := by
  classical
  let e : (ι → M) ≃ₗ[R] (Fin (Fintype.card ι) → M) :=
    LinearEquiv.piCongrLeft R (fun _ => M) (Fintype.equivFin ι)
  exact (ℓ.value_linearEquiv e (powerTorsion_fin _ hM)).trans (ℓ.value_fin hM _)
end TorsionLength
end Lech
end
end OAI
end

-- OAI.RingTheory.Multiplicity.LechLevel
noncomputable section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory CategoryTheory.Limits
open scoped ENNReal ZeroObject
namespace Lech
universe u
variable {R : Type u} [CommRing R]
namespace IdealFiltration
def level (I J : Ideal R) (n : ℕ) : Ideal R := I ^ n ⊔ J
def next (I J : Ideal R) (n : ℕ) : Submodule R (level I J n) :=
  Submodule.comap (level I J n).subtype (level I J (n + 1))
abbrev Piece (I J : Ideal R) (n : ℕ) := level I J n ⧸ next I J n
lemma level_succ_le (I J : Ideal R) (n : ℕ) : level I J (n + 1) ≤ level I J n :=
  sup_le_sup_right (Ideal.pow_le_pow_right (Nat.le_succ n)) _
def inclusion (I J : Ideal R) (n : ℕ) : Piece I J n →ₗ[R] R ⧸ level I J (n + 1) :=
  (next I J n).liftQ (((level I J (n + 1)).mkQ).comp (level I J n).subtype) (by
    intro x hx
    simpa only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.subtype_apply, next, Submodule.mem_comap] using hx)
lemma inclusion_injective (I J : Ideal R) (n : ℕ) :
    Function.Injective (inclusion I J n) := by
  rw [← LinearMap.ker_eq_bot, inclusion, Submodule.ker_liftQ_eq_bot]
  simpa only [LinearMap.ker_comp, Submodule.ker_mkQ, next] using (le_refl (next I J n))
def transition (I J : Ideal R) (n : ℕ) :
    (R ⧸ level I J (n + 1)) →ₗ[R] R ⧸ level I J n :=
  (level I J (n + 1)).mapQ (level I J n) LinearMap.id (level_succ_le I J n)
lemma transition_surjective (I J : Ideal R) (n : ℕ) :
    Function.Surjective (transition I J n) := by
  intro x
  obtain ⟨a, rfl⟩ := (level I J n).mkQ_surjective x
  exact ⟨(level I J (n + 1)).mkQ a, rfl⟩
lemma piece_exact (I J : Ideal R) (n : ℕ) :
    Function.Exact (inclusion I J n) (transition I J n) := by
  rw [LinearMap.exact_iff]
  simp only [inclusion, transition, Submodule.ker_mapQ, Submodule.range_liftQ,
    LinearMap.range_comp, Submodule.range_subtype, Submodule.comap_id]
lemma quotient_torsion (I J : Ideal R) (n : ℕ) :
    powerTorsion I (ModuleCat.of R (R ⧸ level I J n)) := by
  refine ⟨n, ?_⟩
  rw [Ideal.annihilator_quotient]
  exact le_sup_left
lemma piece_torsion (I J : Ideal R) (n : ℕ) :
    powerTorsion I (ModuleCat.of R (Piece I J n)) := by
  have : CategoryTheory.Mono (ModuleCat.ofHom (inclusion I J n)) :=
    (ModuleCat.mono_iff_injective _).mpr (inclusion_injective I J n)
  exact powerTorsion_mono I (ModuleCat.ofHom (inclusion I J n)) (quotient_torsion I J _)
lemma length_successor (I J : Ideal R) (ℓ : TorsionLength I) (n : ℕ) :
    ℓ.value (ModuleCat.of R (R ⧸ level I J (n + 1))) =
      ℓ.value (ModuleCat.of R (Piece I J n)) +
      ℓ.value (ModuleCat.of R (R ⧸ level I J n)) :=
  ℓ.additive_linear (inclusion I J n) (transition I J n)
    (inclusion_injective I J n) (transition_surjective I J n) (piece_exact I J n)
    (quotient_torsion I J _)
lemma length_eq_sum (I J : Ideal R) (ℓ : TorsionLength I) (N : ℕ) :
    ℓ.value (ModuleCat.of R (R ⧸ level I J N)) =
      ∑ n ∈ Finset.range N, ℓ.value (ModuleCat.of R (Piece I J n)) := by
  induction N with
  | zero =>
    have hz : CategoryTheory.Limits.IsZero (ModuleCat.of R (R ⧸ level I J 0)) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      simp only [level, pow_zero, Ideal.one_eq_top, top_sup_eq]
      infer_instance
    simp [ℓ.zero hz]
  | succ N ih => rw [length_successor, ih, Finset.sum_range_succ, add_comm]
lemma length_quotient (I J : Ideal R) (ℓ : TorsionLength I)
    (N : ℕ) (hN : I ^ N ≤ J) :
    ℓ.value (ModuleCat.of R (R ⧸ J)) =
      ∑ n ∈ Finset.range N, ℓ.value (ModuleCat.of R (Piece I J n)) := by
  have h : level I J N = J := sup_eq_right.mpr hN
  exact (congrArg (fun K : Ideal R => ℓ.value (ModuleCat.of R (R ⧸ K))) h).symm.trans
    (length_eq_sum I J ℓ N)
end IdealFiltration
end Lech
open CategoryTheory
namespace Lech
universe u
variable {R : Type u} [CommRing R] {I : Ideal R}
lemma powerTorsion_quotient : powerTorsion I (ModuleCat.of R (R ⧸ I)) := by
  refine ⟨1, ?_⟩
  rw [pow_one, Ideal.annihilator_quotient]
lemma powerTorsion_pi_small {M : Type u} [AddCommGroup M] [Module R M] (ι : Type)
    (hM : powerTorsion I (ModuleCat.of R M)) :
    powerTorsion I (ModuleCat.of R (ι → M)) := by
  obtain ⟨a, ha⟩ := hM
  refine ⟨a, ?_⟩
  intro r hr
  rw [Module.mem_annihilator]
  intro x
  ext i
  exact Module.mem_annihilator.mp (ha hr) (x i)
namespace TorsionLength
variable (ℓ : TorsionLength I)
lemma value_fintype_small {M : Type u} [AddCommGroup M] [Module R M]
    (hM : powerTorsion I (ModuleCat.of R M)) (ι : Type) [Fintype ι] :
    ℓ.value (ModuleCat.of R (ι → M)) = Fintype.card ι • ℓ.value (ModuleCat.of R M) := by
  classical
  let e : (ι → M) ≃ₗ[R] (Fin (Fintype.card ι) → M) :=
    LinearEquiv.piCongrLeft R (fun _ => M) (Fintype.equivFin ι)
  exact (ℓ.value_linearEquiv e (powerTorsion_fin _ hM)).trans (ℓ.value_fin hM _)
end TorsionLength
namespace ResidueGenerators
variable {M : Type u} [AddCommGroup M] [Module R M]
    (hM : I ≤ Module.annihilator R M)
noncomputable def coefficient (m : M) : (R ⧸ I) →ₗ[R] M :=
  I.liftQ (LinearMap.toSpanSingleton R M m) (by
    intro r hr
    exact Module.mem_annihilator.mp (hM hr) m)
@[simp] lemma coefficient_mk (m : M) (r : R) :
    coefficient hM m (Ideal.Quotient.mk I r) = r • m := rfl
variable {ι : Type} [Fintype ι]
noncomputable def map (v : ι → M) : (ι → R ⧸ I) →ₗ[R] M :=
  (Finsupp.lsum R (fun i => coefficient hM (v i))).comp
    (Finsupp.linearEquivFunOnFinite R (R ⧸ I) ι).symm.toLinearMap
lemma generators_mem_range (v : ι → M) (i : ι) : v i ∈ (map hM v).range := by
  classical
  refine ⟨(Finsupp.linearEquivFunOnFinite R (R ⧸ I) ι) (Finsupp.single i 1), ?_⟩
  simp only [map, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Finsupp.lsum_single]
  change (coefficient hM (v i)) (Ideal.Quotient.mk I 1) = v i
  rw [coefficient_mk, one_smul]
lemma surjective_of_span (v : ι → M) (hv : Submodule.span R (Set.range v) = ⊤) :
    Function.Surjective (map hM v) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hv, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact generators_mem_range hM v i
include hM in
lemma value_le (ℓ : TorsionLength I) (v : ι → M)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    ℓ.value (ModuleCat.of R M) ≤ Fintype.card ι • ℓ.value (ModuleCat.of R (R ⧸ I)) := by
  have : Epi (ModuleCat.ofHom (map hM v)) :=
    (ModuleCat.epi_iff_surjective _).mpr (surjective_of_span hM v hv)
  exact (ℓ.le_of_epi (ModuleCat.ofHom (map hM v))
    (powerTorsion_pi_small _ powerTorsion_quotient)).trans_eq
      (ℓ.value_fintype_small powerTorsion_quotient _)
end ResidueGenerators
end Lech
namespace Lech
universe u
variable {R : Type u} [CommRing R]
lemma span_subquotient {ι : Type*} (P Q : Submodule R R) (hQP : Q ≤ P)
    (v : ι → P) (hv : P ≤ Submodule.span R (Set.range (fun i => (v i : R))) ⊔ Q) :
    Submodule.span R (Set.range (fun i =>
      (Submodule.comap P.subtype Q).mkQ (v i))) = ⊤ := by
  change Submodule.span R (Set.range ((Submodule.comap P.subtype Q).mkQ ∘ v)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, Submodule.map_mkQ_eq_top]
  apply Submodule.map_injective_of_injective P.injective_subtype
  rw [Submodule.map_sup, Submodule.map_comap_subtype, inf_eq_right.mpr hQP,
    Submodule.map_span, Submodule.map_subtype_top]
  change Q ⊔ Submodule.span R (P.subtype '' Set.range v) = P
  rw [← Set.range_comp]
  apply le_antisymm
  · exact sup_le hQP (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => (v i).property))
  · simpa only [sup_comm, Function.comp_def, Submodule.subtype_apply] using hv
namespace MonomialSpanning
variable {h : ℕ} (z : Fin h → R)
noncomputable def monic (d : Fin h →₀ ℕ) : R :=
  MvPolynomial.eval z (MvPolynomial.monomial d 1)
lemma span_monic_degree (n : ℕ) :
    Ideal.span (Set.range z) ^ n =
      Ideal.span (monic z '' {d : Fin h →₀ ℕ | d.degree = n}) := by
  have hm : Ideal.map (MvPolynomial.eval z) (MvPolynomial.idealOfVars (Fin h) R) =
      Ideal.span (Set.range z) := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext i
    simp [Function.comp_def]
  rw [← hm, ← Ideal.map_pow, MvPolynomial.pow_idealOfVars_eq_span, Ideal.map_span,
    ← Set.image_comp]
  rfl
lemma monic_mem_power {n : ℕ} {d : Fin h →₀ ℕ} (hd : d.degree = n) :
    monic z d ∈ Ideal.span (Set.range z) ^ n := by
  rw [span_monic_degree]
  exact Ideal.subset_span ⟨d, hd, rfl⟩
lemma monic_mem_powers {a : ℕ} {d : Fin h →₀ ℕ} (i : Fin h) (hd : a ≤ d i) :
    monic z d ∈ Ideal.span (Set.range (fun i => z i ^ a)) := by
  have hs : Finsupp.single i a ≤ d := Finsupp.single_le_iff.mpr hd
  obtain ⟨e, rfl⟩ := exists_add_of_le hs
  simp only [monic, MvPolynomial.monomial_single_add, map_mul, map_pow,
    MvPolynomial.eval_X]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
def Bounded (h a n : ℕ) := {e : Fin h → Fin a // ∑ i, (e i : ℕ) = n}
noncomputable instance boundedFintype (a n : ℕ) : Fintype (Bounded h a n) := by
  classical
  unfold Bounded
  infer_instance
noncomputable def exponent {a n : ℕ} (e : Bounded h a n) : Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e.val i : ℕ))
@[simp] lemma exponent_apply {a n : ℕ} (e : Bounded h a n) (i : Fin h) :
    exponent e i = (e.val i : ℕ) := by simp [exponent]
lemma exponent_degree {a n : ℕ} (e : Bounded h a n) : (exponent e).degree = n := by
  rw [Finsupp.degree_eq_sum]
  simpa only [exponent_apply] using e.property
lemma exists_bounded {a n : ℕ} (d : Fin h →₀ ℕ) (hn : d.degree = n)
    (hd : ∀ i, d i < a) : ∃ e : Bounded h a n, exponent e = d := by
  refine ⟨⟨fun i => ⟨d i, hd i⟩, ?_⟩, ?_⟩
  · exact (Finsupp.degree_eq_sum d).symm.trans hn
  · ext i
    simp [exponent]
lemma power_le_bounded_span (a n : ℕ) :
    Ideal.span (Set.range z) ^ n ≤
      Ideal.span (Set.range (fun e : Bounded h a n => monic z (exponent e))) ⊔
      Ideal.span (Set.range (fun i => z i ^ a)) := by
  classical
  rw [span_monic_degree, Ideal.span_le]
  rintro _ ⟨d, hd, rfl⟩
  by_cases hd' : ∀ i, d i < a
  · obtain ⟨e, rfl⟩ := exists_bounded d hd hd'
    exact (show Ideal.span (Set.range (fun e : Bounded h a n => monic z (exponent e))) ≤ _ from le_sup_left) (Ideal.subset_span ⟨e, rfl⟩)
  · obtain ⟨i, hi⟩ := not_forall.mp hd'
    exact (show Ideal.span (Set.range (fun i => z i ^ a)) ≤ _ from le_sup_right) (monic_mem_powers z i (Nat.le_of_not_gt hi))
end MonomialSpanning
namespace IdealFiltration
lemma piece_annihilator (I J : Ideal R) (n : ℕ) :
    I ≤ Module.annihilator R (Piece I J n) := by
  intro r hr
  rw [Module.mem_annihilator]
  intro x
  obtain ⟨x, rfl⟩ := (next I J n).mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change r * (x : R) ∈ I ^ (n + 1) ⊔ J
  have hm : I * level I J n ≤ level I J (n + 1) := by
    simp only [level, Ideal.mul_sup, pow_succ']
    exact sup_le_sup_left Ideal.mul_le_right _
  exact hm (Ideal.mul_mem_mul hr x.property)
end IdealFiltration
namespace MonomialSpanning
variable {h : ℕ} (z : Fin h → R)
noncomputable def lift (a n : ℕ) (e : Bounded h a n) :
    IdealFiltration.level (Ideal.span (Set.range z))
      (Ideal.span (Set.range (fun i => z i ^ a))) n :=
  ⟨monic z (exponent e), (show Ideal.span (Set.range z) ^ n ≤ _ from le_sup_left)
      (monic_mem_power z (exponent_degree e))⟩
noncomputable def pieceGenerator (a n : ℕ) (e : Bounded h a n) :
    IdealFiltration.Piece (Ideal.span (Set.range z))
      (Ideal.span (Set.range (fun i => z i ^ a))) n :=
  Submodule.Quotient.mk (lift z a n e)
lemma pieceGenerator_span (a n : ℕ) :
    Submodule.span R (Set.range (pieceGenerator z a n)) = ⊤ := by
  apply span_subquotient _ _ (IdealFiltration.level_succ_le _ _ _) (lift z a n)
  apply sup_le
  · exact (power_le_bounded_span z a n).trans
      (sup_le_sup_left (show Ideal.span (Set.range (fun i => z i ^ a)) ≤
        IdealFiltration.level _ _ (n+1) from le_sup_right) _)
  · exact le_sup_of_le_right le_sup_right
lemma piece_value_le (ℓ : TorsionLength (Ideal.span (Set.range z))) (a n : ℕ) :
    ℓ.value (ModuleCat.of R (IdealFiltration.Piece (Ideal.span (Set.range z))
      (Ideal.span (Set.range (fun i => z i ^ a))) n)) ≤
      Fintype.card (Bounded h a n) •
        ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))) := by
  let I : Ideal R := Ideal.span (Set.range z)
  let J : Ideal R := Ideal.span (Set.range (fun i => z i ^ a))
  have hM : I ≤ Module.annihilator R (IdealFiltration.Piece I J n) :=
    IdealFiltration.piece_annihilator I J n
  exact ResidueGenerators.value_le (I := I) (M := IdealFiltration.Piece I J n)
    (ι := Bounded h a n) hM ℓ (pieceGenerator z a n) (pieceGenerator_span z a n)
lemma bounded_degree_le (a : ℕ) (e : Fin h → Fin a) :
    ∑ i, (e i : ℕ) ≤ h * a := by
  calc
    ∑ i, (e i : ℕ) ≤ ∑ _i : Fin h, a :=
      Finset.sum_le_sum fun i _ => (e i).isLt.le
    _ = h * a := by simp
noncomputable def boundedSigmaEquiv (h a : ℕ) :
    (Σ n : Fin (h*a+1), Bounded h a n) ≃ (Fin h → Fin a) where
  toFun e := e.2.val
  invFun e := ⟨⟨∑ i, (e i : ℕ), Nat.lt_succ_of_le (bounded_degree_le a e)⟩, ⟨e, rfl⟩⟩
  left_inv e := by
    rcases e with ⟨⟨n, hn⟩, ⟨e, he⟩⟩
    change ∑ i, (e i : ℕ) = n at he
    subst n
    rfl
  right_inv _ := rfl
lemma sum_bounded_card (h a : ℕ) :
    ∑ n ∈ Finset.range (h*a+1), Fintype.card (Bounded h a n) = a ^ h := by
  have hh := Fintype.card_congr (boundedSigmaEquiv h a)
  rw [Fintype.card_sigma] at hh
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [Fintype.card_fun, Fintype.card_fin] using hh
lemma powers_contain_power (a : ℕ) :
    Ideal.span (Set.range z) ^ (h*a+1) ≤ Ideal.span (Set.range (fun i => z i ^ a)) := by
  have he : IsEmpty (Bounded h a (h*a+1)) := ⟨fun e => by
    have hh := bounded_degree_le a e.val
    rw [e.property] at hh
    omega⟩
  have hh := power_le_bounded_span z a (h*a+1)
  simpa only [Set.range_eq_empty, Ideal.span_empty, bot_sup_eq] using hh
end MonomialSpanning
end Lech
namespace Lech
universe u
lemma ennreal_finite_sum_saturated {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ≥0∞) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hg : ∀ i ∈ s, g i ≠ ⊤) (hs : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  have hf : ∀ i ∈ s, f i ≠ ⊤ := fun i hi => ne_top_of_le_ne_top (hg i hi) (hfg i hi)
  have hr : ∑ i ∈ s, (f i).toReal = ∑ i ∈ s, (g i).toReal := by
    rw [← ENNReal.toReal_sum hf, ← ENNReal.toReal_sum hg, hs]
  have he := (Finset.sum_eq_sum_iff_of_le (fun i hi =>
    (ENNReal.toReal_le_toReal (hf i hi) (hg i hi)).mpr (hfg i hi))).mp hr
  intro i hi
  exact (ENNReal.toReal_eq_toReal_iff' (hf i hi) (hg i hi)).mp (he i hi)
variable {R : Type u} [CommRing R]
namespace TorsionLength
variable {I : Ideal R} (ℓ : TorsionLength I)
lemma kernel_zero_of_surjective_value_eq
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (hM : powerTorsion I (ModuleCat.of R M))
    (hfin : ℓ.value (ModuleCat.of R N) ≠ ⊤)
    (he : ℓ.value (ModuleCat.of R M) = ℓ.value (ModuleCat.of R N)) :
    ℓ.value (ModuleCat.of R f.ker) = 0 := by
  have hh := ℓ.additive_linear f.ker.subtype f f.ker.injective_subtype hf
    f.exact_subtype_ker_map hM
  rw [he] at hh
  exact (ENNReal.add_left_inj hfin).mp (hh.symm.trans (zero_add _).symm)
end TorsionLength
namespace MonomialSpanning
variable {h : ℕ} (z : Fin h → R)
variable (ℓ : TorsionLength (Ideal.span (Set.range z)))
lemma piece_value_eq (a : ℕ)
    (hμ : ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))) ≠ ⊤)
    (ha : ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range (fun i => z i ^ a)))) =
      a ^ h • ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))))
    (n : ℕ) (hn : n < h*a+1) :
    ℓ.value (ModuleCat.of R (IdealFiltration.Piece (Ideal.span (Set.range z))
      (Ideal.span (Set.range (fun i => z i ^ a))) n)) =
      Fintype.card (Bounded h a n) •
        ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))) := by
  apply ennreal_finite_sum_saturated (Finset.range (h*a+1))
      (fun n => ℓ.value (ModuleCat.of R (IdealFiltration.Piece (Ideal.span (Set.range z))
        (Ideal.span (Set.range (fun i => z i ^ a))) n)))
      (fun n => Fintype.card (Bounded h a n) •
        ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))))
  · intro i _
    exact piece_value_le z ℓ a i
  · intro i _
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hμ
  · rw [← IdealFiltration.length_quotient _ _ ℓ _ (powers_contain_power z a),
      Finset.sum_nsmul_assoc, sum_bounded_card, ha]
  · exact Finset.mem_range.mpr hn
lemma piece_map_kernel_zero (a : ℕ)
    (hμ : ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))) ≠ ⊤)
    (ha : ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range (fun i => z i ^ a)))) =
      a ^ h • ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))))
    (n : ℕ) (hn : n < h*a+1) :
    ℓ.value (ModuleCat.of R (ResidueGenerators.map
      (IdealFiltration.piece_annihilator (Ideal.span (Set.range z))
        (Ideal.span (Set.range (fun i => z i ^ a))) n)
      (pieceGenerator z a n)).ker) = 0 := by
  have he := piece_value_eq z ℓ a hμ ha n hn
  apply ℓ.kernel_zero_of_surjective_value_eq _
    (ResidueGenerators.surjective_of_span _ _ (pieceGenerator_span z a n))
    (powerTorsion_pi_small _ powerTorsion_quotient)
  · rw [he, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hμ
  · exact (ℓ.value_fintype_small powerTorsion_quotient _).trans he.symm
end MonomialSpanning
end Lech
end
end OAI
end

-- OAI.RingTheory.Multiplicity.LechBoundedEquiv
noncomputable section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory CategoryTheory.Limits
open scoped ENNReal ZeroObject
open CategoryTheory
namespace Lech
universe u
variable {R : Type u} [CommRing R]
namespace MonomialSpanning
noncomputable def boundedEquivTotal (h a n : ℕ) (hn : n < a) :
    Bounded h a n ≃ {e : Fin h → ℕ // ∑ i, e i = n} where
  toFun e := ⟨fun i => (e.val i : ℕ), e.property⟩
  invFun e := ⟨fun i => ⟨e.val i, by
    have hi : e.val i ≤ ∑ j, e.val j := Finset.single_le_sum
      (fun j _ => Nat.zero_le (e.val j)) (Finset.mem_univ i)
    exact (hi.trans_eq e.property).trans_lt hn⟩, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma bounded_card_of_lt (h a n : ℕ) (hn : n < a) :
    Fintype.card (Bounded h a n) = h.multichoose n := by
  have e := (boundedEquivTotal h a n hn).trans (Sym.equivNatSumOfFintype (Fin h) n).symm
  exact (Fintype.card_congr e).trans (Sym.card_sym_fin_eq_multichoose h n)
variable {h : ℕ} (z : Fin h → R)
lemma powers_le_power (a : ℕ) :
    Ideal.span (Set.range (fun i => z i ^ a)) ≤ Ideal.span (Set.range z) ^ a := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact Ideal.pow_mem_pow (show z i ∈ Ideal.span (Set.range z) from
    Ideal.subset_span ⟨i, rfl⟩) a
lemma piece_value_eq_of_levels (ℓ : TorsionLength (Ideal.span (Set.range z)))
    (a n : ℕ) (hn : n < a) :
    ℓ.value (ModuleCat.of R (IdealFiltration.Piece (Ideal.span (Set.range z))
      (Ideal.span (Set.range (fun i => z i ^ a))) n)) =
    ℓ.value (ModuleCat.of R (IdealFiltration.Piece (Ideal.span (Set.range z)) ⊥ n)) := by
  let I := Ideal.span (Set.range z)
  let J := Ideal.span (Set.range (fun i => z i ^ a))
  have hJ : J ≤ I ^ (n+1) := (powers_le_power z a).trans (Ideal.pow_le_pow_right hn)
  have h₁ : IdealFiltration.level I J n = IdealFiltration.level I ⊥ n := by
    simp only [IdealFiltration.level, sup_bot_eq]
    exact sup_eq_left.mpr (hJ.trans (Ideal.pow_le_pow_right (Nat.le_succ n)))
  have h₂ : IdealFiltration.level I J (n+1) = IdealFiltration.level I ⊥ (n+1) := by
    exact (sup_eq_left.mpr hJ).trans (sup_bot_eq _).symm
  exact congrArg₂ (fun (P Q : Ideal R) =>
    ℓ.value (ModuleCat.of R (P ⧸ Submodule.comap P.subtype Q))) h₁ h₂
lemma ordinary_piece_value (ℓ : TorsionLength (Ideal.span (Set.range z)))
    (hh : 0 < h)
    (hμ : ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))) ≠ ⊤)
    (ha : ∀ a : ℕ, 0 < a →
      ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range (fun i => z i ^ a)))) =
      a ^ h • ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))))
    (n : ℕ) :
    ℓ.value (ModuleCat.of R (IdealFiltration.Piece (Ideal.span (Set.range z)) ⊥ n)) =
      h.multichoose n • ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))) := by
  rw [← piece_value_eq_of_levels z ℓ (n+1) n (Nat.lt_succ_self n)]
  have hn : n < h*(n+1)+1 := by nlinarith
  rw [piece_value_eq z ℓ (n+1) hμ (ha _ (Nat.succ_pos n)) n hn,
    bounded_card_of_lt _ _ _ (Nat.lt_succ_self n)]
lemma power_colength (ℓ : TorsionLength (Ideal.span (Set.range z)))
    (hh : 0 < h)
    (hμ : ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))) ≠ ⊤)
    (ha : ∀ a : ℕ, 0 < a →
      ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range (fun i => z i ^ a)))) =
      a ^ h • ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))))
    (M : ℕ) (hM : 0 < M) :
    ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z) ^ M)) =
      (M+h-1).choose h • ℓ.value (ModuleCat.of R (R ⧸ Ideal.span (Set.range z))) := by
  have he := IdealFiltration.length_eq_sum (Ideal.span (Set.range z)) ⊥ ℓ M
  have hlev : IdealFiltration.level (Ideal.span (Set.range z)) ⊥ M =
      Ideal.span (Set.range z) ^ M := sup_bot_eq _
  have hv := congrArg (fun J : Ideal R => ℓ.value (ModuleCat.of R (R ⧸ J))) hlev
  rw [← hv, he]
  simp_rw [ordinary_piece_value z ℓ hh hμ ha]
  rw [Finset.sum_nsmul_assoc]
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [Nat.sum_range_multichoose]
  congr 2
  omega
end MonomialSpanning
end Lech
namespace Lech.Grading
open DirectSum
variable {R M N ι : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [DecidableEq ι]
variable (G : ι → Submodule R M) [Decomposition G]
variable (f : M →ₗ[R] N)
def imagePiece (i : ι) : Submodule R N := (G i).map f
def pieceMap (i : ι) : G i →ₗ[R] imagePiece G f i :=
  (f.comp (G i).subtype).codRestrict _ (fun x => Submodule.mem_map_of_mem x.property)
omit [DecidableEq ι] [Decomposition G] in
@[simp] lemma pieceMap_coe (i : ι) (x : G i) :
    (pieceMap G f i x : N) = f (x : M) := rfl
def beforeQuotient : M →ₗ[R] ⨁ i, imagePiece G f i :=
  (DirectSum.lmap (pieceMap G f)).comp (decomposeLinearEquiv G).toLinearMap
@[simp] lemma beforeQuotient_piece (i : ι) (x : G i) :
    beforeQuotient G f x = DirectSum.lof R ι (fun i => ↥(imagePiece G f i)) i (pieceMap G f i x) := by
  simp [beforeQuotient]
lemma kernel_le_beforeQuotient (hf : f.ker.IsHomogeneous G) :
    f.ker ≤ (beforeQuotient G f).ker := by
  intro x hx
  apply DFinsupp.ext
  intro i
  apply Subtype.ext
  change f (decompose G x i : M) = 0
  exact hf i hx
noncomputable def imageDecompose (hs : Function.Surjective f)
    (hf : f.ker.IsHomogeneous G) : N →ₗ[R] ⨁ i, imagePiece G f i :=
  ((f.ker).liftQ (beforeQuotient G f) (kernel_le_beforeQuotient G f hf)).comp
    (f.quotKerEquivOfSurjective hs).symm.toLinearMap
@[simp] lemma imageDecompose_map (hs : Function.Surjective f)
    (hf : f.ker.IsHomogeneous G) (x : M) :
    imageDecompose G f hs hf (f x) = beforeQuotient G f x := by
  simp only [imageDecompose, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
lemma recompose_beforeQuotient :
    (DirectSum.coeLinearMap (imagePiece G f)).comp (beforeQuotient G f) = f := by
  apply DirectSum.decompose_lhom_ext G
  intro i
  ext x
  simp [beforeQuotient_piece]
noncomputable def imageDecomposition (hs : Function.Surjective f)
    (hf : f.ker.IsHomogeneous G) : Decomposition (imagePiece G f) :=
  Decomposition.ofLinearMap (imagePiece G f) (imageDecompose G f hs hf)
    (by
      ext y
      obtain ⟨x, rfl⟩ := hs y
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, imageDecompose_map] using
        DFunLike.congr_fun (recompose_beforeQuotient G f) x)
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      obtain ⟨a, ha, he⟩ := x.property
      have hx : x = pieceMap G f i ⟨a, ha⟩ := Subtype.ext he.symm
      rw [hx]
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, pieceMap_coe, imageDecompose_map]
      exact beforeQuotient_piece G f i ⟨a, ha⟩)
variable (P : Submodule R M)
def subPiece (i : ι) : Submodule R P := Submodule.comap P.subtype (G i)
def subPieceMap (i : ι) : subPiece G P i →ₗ[R] G i :=
  { toFun := fun x => ⟨x.val.val, x.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
def subDecompose (hP : P.IsHomogeneous G) : P →ₗ[R] ⨁ i, subPiece G P i where
  toFun x :=
    { toFun := fun i => ⟨⟨decompose G x i, hP i x.property⟩, (decompose G x i).property⟩
      support' := (decompose G x).support'.map fun s =>
        ⟨s.val, fun i => (s.property i).imp id (fun hz => by
          apply Subtype.ext
          apply Subtype.ext
          change (decompose G x i : M) = 0
          exact congrArg (fun y : G i => (y : M)) hz)⟩ }
  map_add' x y := by
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    apply Subtype.ext
    change (decompose G ((x : M) + (y : M)) i : M) =
      (decompose G x i : M) + (decompose G y i : M)
    exact congrArg (fun z : G i => (z : M)) (DFunLike.congr_fun (map_add (decomposeAddEquiv G) (x : M) (y : M)) i)
  map_smul' a x := by
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    apply Subtype.ext
    change (decompose G (a • (x : M)) i : M) = a • (decompose G x i : M)
    exact congrArg (fun z : G i => (z : M)) (DFunLike.congr_fun (decompose_smul G a x) i)
@[simp] lemma subDecompose_lmap (hP : P.IsHomogeneous G) (x : P) :
    DirectSum.lmap (subPieceMap G P) (subDecompose G P hP x) = decompose G x := by
  apply DFinsupp.ext
  intro i
  rfl
omit [Decomposition G] in
lemma sub_lmap_recompose :
    P.subtype.comp (DirectSum.coeLinearMap (subPiece G P)) =
      (DirectSum.coeLinearMap G).comp (DirectSum.lmap (subPieceMap G P)) := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, DirectSum.lmap_lof]
  rfl
noncomputable def subDecomposition (hP : P.IsHomogeneous G) :
    Decomposition (subPiece G P) :=
  Decomposition.ofLinearMap (subPiece G P) (subDecompose G P hP)
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have h := DFunLike.congr_fun (sub_lmap_recompose G P) (subDecompose G P hP x)
      simp only [LinearMap.comp_apply, subDecompose_lmap] at h
      exact h.trans ((decompose G).symm_apply_apply x))
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      apply DFinsupp.ext
      intro j
      apply Subtype.ext
      apply Subtype.ext
      change (decompose G (x.val : M) j : M) = ((DirectSum.of (fun i => ↥(subPiece G P i)) i x) j : M)
      have hx : ((x : P) : M) ∈ G i := x.property
      rw [decompose_of_mem G hx]
      by_cases hij : i = j
      · subst j
        simp
      · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)])
end Lech.Grading
namespace Lech
namespace IdealGraded
variable {A : Type*} [CommRing A]
def nextPower (I : Ideal A) (n : ℕ) : Submodule A ↥(I ^ n) :=
  Submodule.comap (I ^ n).subtype (I ^ (n + 1))
abbrev Piece (I : Ideal A) (n : ℕ) := ↥(I ^ n) ⧸ nextPower I n
lemma pow_succ_le (I : Ideal A) (n : ℕ) : I ^ (n + 1) ≤ I ^ n := by
  exact Ideal.pow_le_pow_right (Nat.le_succ n)
lemma torsion_piece (I : Ideal A) (n : ℕ) :
    Module.IsTorsionBySet A (Piece I n) I := by
  rw [Module.isTorsionBySet_quotient_iff]
  intro x a ha
  change a * (x : A) ∈ I ^ (n + 1)
  rw [pow_succ']
  exact Ideal.mul_mem_mul ha x.property
noncomputable instance pieceModule (I : Ideal A) (n : ℕ) :
    Module (A ⧸ I) (Piece I n) := (torsion_piece I n).module
instance pieceTower (I : Ideal A) (n : ℕ) :
    IsScalarTower A (A ⧸ I) (Piece I n) :=
  (torsion_piece I n).isScalarTower
def inclusion (I : Ideal A) (n : ℕ) : Piece I n →ₗ[A] A ⧸ I ^ (n + 1) :=
  (nextPower I n).liftQ (((I ^ (n + 1)).mkQ).comp (I ^ n).subtype) (by
    intro x hx
    simpa only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.subtype_apply, nextPower, Submodule.mem_comap] using hx)
lemma inclusion_injective (I : Ideal A) (n : ℕ) :
    Function.Injective (inclusion I n) := by
  rw [← LinearMap.ker_eq_bot, inclusion, Submodule.ker_liftQ_eq_bot]
  simpa only [LinearMap.ker_comp, Submodule.ker_mkQ, nextPower] using (le_refl (nextPower I n))
def transition (I : Ideal A) (n : ℕ) :
    (A ⧸ I ^ (n + 1)) →ₗ[A] (A ⧸ I ^ n) :=
  (I ^ (n + 1)).mapQ (I ^ n) LinearMap.id (pow_succ_le I n)
lemma transition_surjective (I : Ideal A) (n : ℕ) :
    Function.Surjective (transition I n) := by
  intro x
  obtain ⟨a, rfl⟩ := (I ^ n).mkQ_surjective x
  exact ⟨(I ^ (n + 1)).mkQ a, rfl⟩
lemma piece_exact (I : Ideal A) (n : ℕ) :
    Function.Exact (inclusion I n) (transition I n) := by
  rw [LinearMap.exact_iff]
  simp only [inclusion, transition, Submodule.ker_mapQ, Submodule.range_liftQ,
    LinearMap.range_comp, Submodule.range_subtype, Submodule.comap_id]
lemma length_successor (I : Ideal A) (n : ℕ) :
    Module.length A (A ⧸ I ^ (n + 1)) =
      Module.length A (Piece I n) + Module.length A (A ⧸ I ^ n) :=
  Module.length_eq_add_of_exact (inclusion I n) (transition I n)
    (inclusion_injective I n) (transition_surjective I n) (piece_exact I n)
lemma length_eq_sum (I : Ideal A) (N : ℕ) :
    Module.length A (A ⧸ I ^ N) =
      ∑ n ∈ Finset.range N, Module.length A (Piece I n) := by
  induction N with
  | zero => simp
  | succ N ih => rw [length_successor, ih, Finset.sum_range_succ, add_comm]
instance pieceFinite [IsNoetherianRing A] (I : Ideal A) (n : ℕ) :
    Module.Finite (A ⧸ I) (Piece I n) :=
  Module.Finite.of_restrictScalars_finite A (A ⧸ I) (Piece I n)
lemma length_piece_eq_finrank [IsNoetherianRing A] (I : Ideal A) [I.IsMaximal] (n : ℕ) :
    Module.length A (Piece I n) = (Module.finrank (A ⧸ I) (Piece I n) : ℕ∞) := by
  let := Ideal.Quotient.field I
  rw [Module.length_eq_of_surjective (R := A ⧸ I)
    (by simpa only [Ideal.Quotient.algebraMap_eq] using Ideal.Quotient.mk_surjective),
    Module.length_eq_finrank]
end IdealGraded
end Lech
namespace Lech.IdealGraded
open Polynomial DirectSum
open scoped Classical
variable {R : Type*} [CommRing R] (I : Ideal R)
def monomial (i : ℕ) : ↥(I ^ i) →ₗ[R] reesAlgebra I :=
  ((Polynomial.monomial i).comp (I ^ i).subtype).codRestrict (reesAlgebra I).toSubmodule
    (fun x => reesAlgebra.monomial_mem.mpr x.property)
@[simp] lemma monomial_coe (i : ℕ) (x : ↥(I ^ i)) :
    (monomial I i x : R[X]) = Polynomial.monomial i (x : R) := rfl
def coefficient (i : ℕ) : reesAlgebra I →ₗ[R] ↥(I ^ i) :=
  ((Polynomial.lcoeff R i).comp (reesAlgebra I).val.toLinearMap).codRestrict _
    (fun p => p.property i)
@[simp] lemma coefficient_coe (i : ℕ) (p : reesAlgebra I) :
    (coefficient I i p : R) = (p : R[X]).coeff i := rfl
@[simp] lemma coefficient_monomial (i : ℕ) (x : ↥(I ^ i)) :
    coefficient I i (monomial I i x) = x := by
  apply Subtype.ext
  change (Polynomial.monomial i (x : R)).coeff i = (x : R)
  simp
lemma monomial_injective (i : ℕ) : Function.Injective (monomial I i) :=
  Function.LeftInverse.injective (coefficient_monomial I i)
abbrev reesGrade (i : ℕ) : Submodule R (reesAlgebra I) := (monomial I i).range
def component (i : ℕ) : reesAlgebra I →ₗ[R] reesGrade I i :=
  (monomial I i).rangeRestrict.comp (coefficient I i)
@[simp] lemma component_coe (i : ℕ) (p : reesAlgebra I) :
    ((component I i p : reesAlgebra I) : R[X]) = Polynomial.monomial i ((p : R[X]).coeff i) := rfl
noncomputable def reesDecompose : reesAlgebra I →ₗ[R] ⨁ i, reesGrade I i where
  toFun p :=
    { toFun := fun i => component I i p
      support' := by
        classical
        exact Trunc.mk ⟨(p : R[X]).support.val, fun i => by
          by_cases hi : i ∈ (p : R[X]).support
          · exact Or.inl hi
          · apply Or.inr
            apply Subtype.ext
            apply Subtype.ext
            simp [component_coe, Polynomial.notMem_support_iff.mp hi]⟩ }
  map_add' p q := by apply DFinsupp.ext; intro i; exact (component I i).map_add p q
  map_smul' a p := by apply DFinsupp.ext; intro i; exact (component I i).map_smul a p
@[simp] lemma reesDecompose_apply (p : reesAlgebra I) (i : ℕ) :
    reesDecompose I p i = component I i p := rfl
lemma reesDecompose_support (p : reesAlgebra I) :
    (reesDecompose I p).support = (p : R[X]).support := by
  classical
  ext i
  simp only [DFinsupp.mem_support_iff, Polynomial.mem_support_iff, reesDecompose_apply]
  have he : component I i p = 0 ↔ (p : R[X]).coeff i = 0 := by
    rw [← Subtype.val_inj, ← Subtype.val_inj]
    simp only [component_coe, ZeroMemClass.coe_zero, Polynomial.monomial_eq_zero_iff]
  exact not_congr he
lemma reesDecompose_monomial (i : ℕ) (x : ↥(I ^ i)) :
    reesDecompose I (monomial I i x) =
      DirectSum.lof R ℕ (fun i => ↥(reesGrade I i)) i ((monomial I i).rangeRestrict x) := by
  rw [DirectSum.lof_eq_of]
  apply DFinsupp.ext
  intro j
  apply Subtype.ext
  apply Subtype.ext
  by_cases hij : i = j
  · subst j
    simp [component_coe]
  · simp [component_coe, Polynomial.coeff_monomial, hij,
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
noncomputable instance reesDecomposition : Decomposition (reesGrade I) :=
  Decomposition.ofLinearMap _ (reesDecompose I)
    (by
      classical
      apply LinearMap.ext
      intro p
      apply Subtype.ext
      rw [LinearMap.comp_apply, DirectSum.coeLinearMap_eq_dfinsuppSum]
      change (∑ i ∈ (reesDecompose I p).support,
        (reesDecompose I p i : reesAlgebra I) : reesAlgebra I).val = (p : R[X])
      rw [reesDecompose_support]
      change (reesAlgebra I).val (∑ i ∈ (p : R[X]).support,
        (reesDecompose I p i : reesAlgebra I)) = (p : R[X])
      rw [map_sum]
      simp only [reesDecompose_apply]
      exact (Polynomial.as_sum_support p.val).symm)
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      rintro ⟨p, x, rfl⟩
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change reesDecompose I (monomial I i x) = _
      convert reesDecompose_monomial I i x using 1
      rfl)
@[simp] lemma rees_decompose_val (p : reesAlgebra I) (i : ℕ) :
    ((decompose (reesGrade I) p i : reesAlgebra I) : R[X]) =
      Polynomial.monomial i (p.val.coeff i) := rfl
def shifted : Ideal (reesAlgebra I) :=
  { add_mem' hp hq i := by simpa using (I ^ (i + 1)).add_mem (hp i) (hq i)
    carrier := {p | ∀ i, (p : R[X]).coeff i ∈ I ^ (i + 1)}
    zero_mem' i := by simp
    smul_mem' p q hq i := by
      change ((p : R[X]) * (q : R[X])).coeff i ∈ _
      rw [Polynomial.coeff_mul]
      apply Ideal.sum_mem
      rintro ⟨j, k⟩ hjk
      have hi : j + k = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
      have hh := Ideal.mul_mem_mul (p.property j) (hq k)
      rw [← pow_add] at hh
      simpa only [← hi, Nat.add_assoc] using hh }
lemma shifted_homogeneous : SetLike.IsHomogeneous (reesGrade I) (shifted I) := by
  intro i p hp j
  change (Polynomial.monomial i (p.val.coeff i)).coeff j ∈ I ^ (j + 1)
  by_cases hij : i = j
  · subst j
    simpa using hp i
  · simp [Polynomial.coeff_monomial, hij]
end Lech.IdealGraded
end
end OAI
end
