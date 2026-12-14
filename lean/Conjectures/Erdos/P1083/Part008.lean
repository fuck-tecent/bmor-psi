import Mathlib

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertDimension
noncomputable section
namespace OAI
namespace PiExponentJets.W24
section OrderLifting
variable {α β : Type*} [PartialOrder α] [PartialOrder β]
theorem exists_chain_lift_last (f : α → β) (hs : Function.Surjective f)
    (hu : ∀ a b, f a < b → ∃ a', a < a' ∧ f a' = b)
    (p : LTSeries β) :
    ∃ q : LTSeries α, q.length = p.length ∧ f q.last = p.last := by
  induction p using RelSeries.inductionOn' with
  | singleton b =>
      obtain ⟨a, ha⟩ := hs b
      exact ⟨RelSeries.singleton _ a, rfl, ha⟩
  | snoc p b hb ih =>
      obtain ⟨q, hlen, hlast⟩ := ih
      obtain ⟨a, ha, hab⟩ := hu q.last b (hlast.symm ▸ hb)
      refine ⟨q.snoc a ha, ?_, ?_⟩
      · simp only [RelSeries.snoc_length, hlen]
      · simpa only [RelSeries.last_snoc] using hab
theorem krullDim_le_of_goingUp (f : α → β) (hs : Function.Surjective f)
    (hu : ∀ a b, f a < b → ∃ a', a < a' ∧ f a' = b) :
    Order.krullDim β ≤ Order.krullDim α := by
  unfold Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨q, hlen, _⟩ := exists_chain_lift_last f hs hu p
  exact hlen ▸ le_iSup (fun q : LTSeries α => (q.length : WithBot ℕ∞)) q
end OrderLifting
section IntegralDimension
variable {A B : Type*} [CommRing A] [CommRing B]
theorem ringKrullDim_eq_of_integral_injective (f : A →+* B)
    (hf : Function.Injective f) (hi : f.IsIntegral) :
    ringKrullDim B = ringKrullDim A := by
  let : Algebra A B := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hi⟩
  let c : PrimeSpectrum B → PrimeSpectrum A :=
    fun p => ⟨p.asIdeal.comap f, inferInstance⟩
  have hc : StrictMono c := by
    intro p q hpq
    obtain ⟨hpq', x, hxq, hxp⟩ := SetLike.lt_iff_le_and_exists.mp (show p.asIdeal < q.asIdeal from hpq)
    exact Ideal.under_lt_under_of_integral_mem_sdiff hpq' ⟨hxq, hxp⟩
      (Algebra.IsIntegral.isIntegral x)
  have hs : Function.Surjective c := by
    intro p
    obtain ⟨q, _, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      p.asIdeal (⊥ : Ideal B) (by
        change RingHom.ker f ≤ p.asIdeal
        rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]
        exact bot_le)
    exact ⟨⟨q, hq⟩, PrimeSpectrum.ext hqp⟩
  have hu : ∀ a b, c a < b → ∃ a', a < a' ∧ c a' = b := by
    intro a b hab
    obtain ⟨q, haq, hq, hqb⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    refine ⟨⟨q, hq⟩, lt_of_le_of_ne haq ?_, PrimeSpectrum.ext hqb⟩
    intro heq
    have he : c a = b := by
      rw [heq]
      exact PrimeSpectrum.ext hqb
    exact hab.ne he
  exact le_antisymm (Order.krullDim_le_of_strictMono c hc)
    (krullDim_le_of_goingUp c hs hu)
end IntegralDimension
variable (k R : Type*) [Field k] [CommRing R] [Nontrivial R] [Algebra k R]
  [Algebra.FiniteType k R]
theorem exists_finite_normalization_with_dimension :
    ∃ s : ℕ, ∃ g : MvPolynomial (Fin s) k →ₐ[k] R,
      Function.Injective g ∧ g.Finite ∧ ringKrullDim R = (s : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  refine ⟨s, g, hg, hfin, ?_⟩
  have hd := ringKrullDim_eq_of_integral_injective g.toRingHom hg hfin.to_isIntegral
  simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_natCard, Nat.card_fin, zero_add, WithBot.coe_natCast] using hd
end PiExponentJets.W24
end OAI
end

-- OAI.NumberTheory.PiExponent.Geometry.NormalizationGrowth
noncomputable section
namespace OAI
namespace PiExponentJets.W24
open MvPolynomial
section Substitution
variable {k σ τ : Type*} [CommSemiring k]
theorem totalDegree_aeval_le (F : τ → MvPolynomial σ k) (D : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ D) (p : MvPolynomial τ k) :
    (aeval F p).totalDegree ≤ p.totalDegree * D := by
  classical
  have hm (d : τ →₀ ℕ) (c : k) :
      (aeval F (monomial d c)).totalDegree ≤ (d.sum fun _ e => e) * D := by
    rw [aeval_monomial, Finsupp.prod]
    calc
      (algebraMap k (MvPolynomial σ k) c *
          ∏ i ∈ d.support, F i ^ d i).totalDegree
          ≤ (∏ i ∈ d.support, F i ^ d i).totalDegree := by
            simpa only [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add] using
              totalDegree_mul (C c) (∏ i ∈ d.support, F i ^ d i)
      _ ≤ ∑ i ∈ d.support, (F i ^ d i).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ d.support, d i * D :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow (F i) (d i)).trans (Nat.mul_le_mul_left _ (hF i))
      _ = (d.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
  have he : aeval F p = ∑ d ∈ p.support, aeval F (monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [he]
  exact totalDegree_finsetSum_le fun d hd =>
    (hm d (p.coeff d)).trans (Nat.mul_le_mul_right D (le_totalDegree hd))
end Substitution
variable {k σ : Type*} [Field k] [Finite σ]
noncomputable def quotientDegreeFiltration (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    Submodule k (MvPolynomial σ k ⧸ I) :=
  (restrictTotalDegree σ k n).map (Ideal.Quotient.mkₐ k I).toLinearMap
noncomputable instance quotientDegreeFiltration_finite (I : Ideal (MvPolynomial σ k))
    (n : ℕ) : Module.Finite k (quotientDegreeFiltration I n) := by
  unfold quotientDegreeFiltration
  infer_instance
omit [Finite σ] in
theorem normalization_mem_quotientDegreeFiltration {τ : Type*}
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial τ k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (F : τ → MvPolynomial σ k)
    (hF : ∀ i, Ideal.Quotient.mk I (F i) = g (X i))
    (D : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D)
    (n : ℕ) (p : MvPolynomial τ k) (hp : p.totalDegree ≤ n) :
    g p ∈ quotientDegreeFiltration I (n * D) := by
  have he : (Ideal.Quotient.mkₐ k I).comp (aeval F) = g := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X]
    exact hF i
  refine Submodule.mem_map.mpr ⟨aeval F p,
    (mem_restrictTotalDegree σ _ _).mpr
      ((totalDegree_aeval_le F D hD p).trans (Nat.mul_le_mul_right D hp)), ?_⟩
  exact AlgHom.congr_fun he p
theorem normalization_lower_growth {τ : Type*} [Fintype τ]
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial τ k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) :
    ∃ D : ℕ, ∀ n : ℕ,
      Module.finrank k (restrictTotalDegree τ k n) ≤
        Module.finrank k (quotientDegreeFiltration I (n * D)) := by
  classical
  choose F hF using fun i : τ => Ideal.Quotient.mk_surjective (g (X i))
  let D := Finset.univ.sup fun i => (F i).totalDegree
  have hD : ∀ i, (F i).totalDegree ≤ D := fun i =>
    Finset.le_sup (f := fun j : τ => (F j).totalDegree) (Finset.mem_univ i)
  refine ⟨D, fun n => ?_⟩
  let L : restrictTotalDegree τ k n →ₗ[k] quotientDegreeFiltration I (n * D) :=
    { toFun := fun p => ⟨g p, normalization_mem_quotientDegreeFiltration I g F hF D hD
        n p ((mem_restrictTotalDegree τ _ _).mp p.property)⟩
      map_add' := fun p q => Subtype.ext (g.map_add p q)
      map_smul' := fun c p => Subtype.ext (g.toLinearMap.map_smul c p) }
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro p q hpq
  exact Subtype.ext (hg (congrArg Subtype.val hpq))
end PiExponentJets.W24
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalLength
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
theorem quotient_length_antitone {P Q : Submodule R M} (hPQ : P ≤ Q) :
    Module.length R (M ⧸ Q) ≤ Module.length R (M ⧸ P) :=
  Module.length_le_of_surjective (Submodule.factor hPQ)
    (Submodule.factor_surjective hPQ)
theorem ideal_quotient_length_le {a J : Ideal R} (haJ : a ≤ J) :
    Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ a) :=
  quotient_length_antitone haJ
theorem ideal_quotient_length_le_of_bound {a J : Ideal R} (haJ : a ≤ J)
    {B : ℕ∞} (hbound : Module.length R (R ⧸ a) ≤ B) :
    Module.length R (R ⧸ J) ≤ B :=
  (ideal_quotient_length_le haJ).trans hbound
theorem ideal_quotient_finite_length {a J : Ideal R} (haJ : a ≤ J)
    (ha : IsFiniteLength R (R ⧸ a)) : IsFiniteLength R (R ⧸ J) :=
  ha.of_surjective (Submodule.factor_surjective haJ)
theorem ideal_quotient_length_le_of_degree_bound {a J : Ideal R} (haJ : a ≤ J)
    {degree B : ℕ∞} (hdegree : 1 ≤ degree)
    (hbound : Module.length R (R ⧸ a) * degree ≤ B) :
    Module.length R (R ⧸ J) ≤ B := by
  apply ideal_quotient_length_le_of_bound haJ
  exact (le_mul_of_one_le_right' hdegree).trans hbound
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedComponent
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {R : Type*} [CommRing R]
theorem radical_mem_minimalPrimes (I : Ideal R) [I.radical.IsPrime] :
    I.radical ∈ I.minimalPrimes := by
  rw [← Ideal.radical_minimalPrimes, Ideal.minimalPrimes_eq_subsingleton_self]
  exact Set.mem_singleton _
theorem mem_minimalPrimes_of_localized_radical
    (I P : Ideal R) [P.IsPrime]
    (hrad : (I.map (algebraMap R (Localization.AtPrime P))).radical =
      IsLocalRing.maximalIdeal (Localization.AtPrime P)) :
    P ∈ I.minimalPrimes := by
  have hp : (I.map (algebraMap R (Localization.AtPrime P))).radical.IsPrime := by
    rw [hrad]
    infer_instance
  let := hp
  have hm := radical_mem_minimalPrimes (I.map (algebraMap R (Localization.AtPrime P)))
  rw [hrad, IsLocalization.minimalPrimes_map P.primeCompl (Localization.AtPrime P)] at hm
  change (IsLocalRing.maximalIdeal (Localization.AtPrime P)).comap
    (algebraMap R (Localization.AtPrime P)) ∈ I.minimalPrimes at hm
  simpa only [Localization.AtPrime.under_maximalIdeal] using hm
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedRadical
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {R : Type*} [CommRing R]
theorem localized_radical_eq_maximal_of_mem_minimalPrimes
    (I P : Ideal R) [P.IsPrime] (hP : P ∈ I.minimalPrimes) :
    (I.map (algebraMap R (Localization.AtPrime P))).radical =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  have hreverse : P.map (algebraMap R (Localization.AtPrime P)) ≤
      (I.map (algebraMap R (Localization.AtPrime P))).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hqI, hq⟩
    obtain ⟨hqprime, hqP⟩ :=
      ((IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime P) P) ⟨q, hq⟩).2
    rw [Ideal.map_le_iff_le_comap] at hqI ⊢
    exact hP.2 ⟨hqprime, hqI⟩ hqP
  have hmprime : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrime := inferInstance
  apply le_antisymm
  · apply hmprime.radical_le_iff.mpr
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hP.1.2
  · simpa only [Localization.AtPrime.map_eq_maximalIdeal] using hreverse
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.Geometry.FiniteNormalizationGrowth
noncomputable section
namespace OAI
namespace PiExponentJets.W29
open MvPolynomial Submodule
open scoped BigOperators
section CoefficientPieces
variable {k R τ : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype τ] {m : ℕ}
noncomputable def boundedCoefficientMap (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) :
    (Fin m → restrictTotalDegree τ k n) →ₗ[k] R where
  toFun p := ∑ j, g (p j) * e j
  map_add' p q := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [map_smul, Finset.smul_sum]
noncomputable def generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) : Submodule k R :=
  LinearMap.range (boundedCoefficientMap g e n)
omit [Fintype τ] in
lemma mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R)
    (n : ℕ) (r : R) : r ∈ generatorPiece g e n ↔
      ∃ p : Fin m → MvPolynomial τ k,
        (∀ j, (p j).totalDegree ≤ n) ∧ (∑ j, g (p j) * e j) = r := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun j => p j, fun j => (mem_restrictTotalDegree τ _ _).mp (p j).property, rfl⟩
  · rintro ⟨p, hp, hpr⟩
    exact ⟨fun j => ⟨p j, (mem_restrictTotalDegree τ _ _).mpr (hp j)⟩, hpr⟩
omit [Fintype τ] in
lemma generatorPiece_mono (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R) :
    Monotone (generatorPiece g e) := by
  intro a b hab r hr
  obtain ⟨p, hp, hpr⟩ := (mem_generatorPiece g e a r).mp hr
  exact (mem_generatorPiece g e b r).mpr ⟨p, fun j => (hp j).trans hab, hpr⟩
noncomputable instance generatorPiece_finite (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) : Module.Finite k (generatorPiece g e n) := by
  unfold generatorPiece
  infer_instance
lemma finrank_generatorPiece_le (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) :
    Module.finrank k (generatorPiece g e n) ≤
      m * Module.finrank k (restrictTotalDegree τ k n) := by
  calc
    Module.finrank k (generatorPiece g e n) ≤
        Module.finrank k (Fin m → restrictTotalDegree τ k n) :=
      LinearMap.finrank_range_le (boundedCoefficientMap g e n)
    _ = m * Module.finrank k (restrictTotalDegree τ k n) := by
      rw [Module.finrank_pi_fintype]
      simp
omit [Fintype τ] in
lemma mul_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R)
    (x : R) (A : Fin m → Fin m → MvPolynomial τ k) (D : ℕ)
    (hA : ∀ j, x * e j = ∑ l, g (A j l) * e l)
    (hD : ∀ j l, (A j l).totalDegree ≤ D)
    {n : ℕ} {r : R} (hr : r ∈ generatorPiece g e n) :
    x * r ∈ generatorPiece g e (n + D) := by
  classical
  obtain ⟨p, hp, rfl⟩ := (mem_generatorPiece g e n r).mp hr
  apply (mem_generatorPiece g e (n + D) _).mpr
  refine ⟨fun l => ∑ j, p j * A j l, ?_, ?_⟩
  · intro l
    exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul (p j) (A j l)).trans (Nat.add_le_add (hp j) (hD j l))
  · simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      (∑ l, g (p j) * g (A j l) * e l) =
          g (p j) * (∑ l, g (A j l) * e l) := by
            simp only [Finset.mul_sum, mul_assoc]
      _ = x * (g (p j) * e j) := by rw [← hA j]; ring
end CoefficientPieces
section FiniteMatrices
variable {k R σ τ : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype σ]
theorem finite_multiplication_matrices (g : MvPolynomial τ k →ₐ[k] R)
    (hfin : g.Finite) (x : σ → R) :
    ∃ (m D E : ℕ) (e : Fin m → R)
      (A : σ → Fin m → Fin m → MvPolynomial τ k),
      (∀ i j, x i * e j = ∑ l, g (A i j l) * e l) ∧
      (∀ i j l, (A i j l).totalDegree ≤ D) ∧
      (1 : R) ∈ generatorPiece g e E := by
  classical
  let : Algebra (MvPolynomial τ k) R := g.toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial τ k) R := hfin
  obtain ⟨m, e, he⟩ := Module.Finite.exists_fin (R := MvPolynomial τ k) (M := R)
  have hex (r : R) : ∃ p : Fin m → MvPolynomial τ k, ∑ j, g (p j) * e j = r := by
    have hr : r ∈ Submodule.span (MvPolynomial τ k) (Set.range e) := by rw [he]; trivial
    obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hr
    refine ⟨p, ?_⟩
    change (∑ j, g (p j) * e j) = r at hp
    exact hp
  choose A hA using fun i j => hex (x i * e j)
  obtain ⟨p, hp⟩ := hex 1
  let D := Finset.univ.sup fun i => Finset.univ.sup fun j =>
    Finset.univ.sup fun l => (A i j l).totalDegree
  let E := Finset.univ.sup fun j => (p j).totalDegree
  refine ⟨m, D, E, e, A, fun i j => (hA i j).symm, ?_, ?_⟩
  · intro i j l
    calc
      (A i j l).totalDegree
          ≤ Finset.univ.sup (fun l => (A i j l).totalDegree) :=
            Finset.le_sup (f := fun l => (A i j l).totalDegree) (Finset.mem_univ l)
      _ ≤ Finset.univ.sup (fun j => Finset.univ.sup (fun l => (A i j l).totalDegree)) :=
            Finset.le_sup (f := fun j => Finset.univ.sup
              (fun l => (A i j l).totalDegree)) (Finset.mem_univ j)
      _ ≤ D := Finset.le_sup (f := fun i => Finset.univ.sup
          (fun j => Finset.univ.sup (fun l => (A i j l).totalDegree)))
          (Finset.mem_univ i)
  · exact (mem_generatorPiece g e E 1).mpr
      ⟨p, fun j => Finset.le_sup (f := fun j => (p j).totalDegree)
        (Finset.mem_univ j), hp⟩
end FiniteMatrices
section Propagation
variable {k R σ τ : Type*} [Field k] [CommRing R] [Algebra k R]
  {m D E : ℕ}
lemma variable_pow_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    {n : ℕ} {r : R} (hr : r ∈ generatorPiece g e n) (i : σ) (a : ℕ) :
    r * f (X i) ^ a ∈ generatorPiece g e (n + a * D) := by
  induction a with
  | zero => simpa using hr
  | succ a ih =>
    have h := mul_mem_generatorPiece g e (f (X i)) (A i) D (hA i) (hD i) ih
    have hdeg : n + (a + 1) * D = n + a * D + D := by ring
    rw [hdeg]
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
lemma monomial_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    (h1 : (1 : R) ∈ generatorPiece g e E) (a : σ →₀ ℕ) (c : k) :
    f (monomial a c) ∈ generatorPiece g e (E + (a.sum fun _ e => e) * D) := by
  classical
  induction a using Finsupp.induction with
  | zero =>
    have h := (generatorPiece g e E).smul_mem c h1
    simpa only [Finsupp.sum_zero_index, zero_mul, add_zero, ← C_apply,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def, mul_one] using h
  | single_add i a b hbi ha ih =>
    have h := variable_pow_mem_generatorPiece g e f A hA hD ih i a
    have hsum : (Finsupp.single i a + b).sum (fun _ e => e) =
        a + b.sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (by rfl)]
    have hdeg : E + ((Finsupp.single i a + b).sum fun _ e => e) * D =
        E + (b.sum fun _ e => e) * D + a * D := by
      rw [hsum]
      ring
    rw [hdeg, monomial_single_add, map_mul, map_pow]
    simpa only [mul_comm] using h
lemma polynomial_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    (h1 : (1 : R) ∈ generatorPiece g e E) (p : MvPolynomial σ k) :
    f p ∈ generatorPiece g e (E + p.totalDegree * D) := by
  classical
  have he : f p = ∑ a ∈ p.support, f (monomial a (p.coeff a)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  exact generatorPiece_mono g e
    (Nat.add_le_add_left (Nat.mul_le_mul_right D (le_totalDegree ha)) E)
    (monomial_mem_generatorPiece g e f A hA hD h1 a (p.coeff a))
end Propagation
variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]
theorem finite_normalization_upper_growth
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial τ k →ₐ[k] (MvPolynomial σ k ⧸ I)) (hfin : g.Finite) :
    ∃ C E : ℕ, 0 < C ∧ ∀ n : ℕ,
      Module.finrank k (W24.quotientDegreeFiltration I n) ≤
        C * Module.finrank k (restrictTotalDegree τ k (C * n + E)) := by
  classical
  let f := Ideal.Quotient.mkₐ k I
  obtain ⟨m, D, E, e, A, hA, hD, h1⟩ :=
    finite_multiplication_matrices g hfin (fun i : σ => f (X i))
  let C := max (max m D) 1
  have hmC : m ≤ C := (le_max_left m D).trans (le_max_left _ _)
  have hDC : D ≤ C := (le_max_right m D).trans (le_max_left _ _)
  refine ⟨C, E, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun n => ?_⟩
  have hle : W24.quotientDegreeFiltration I n ≤ generatorPiece g e (C * n + E) := by
    rintro r ⟨p, hp, rfl⟩
    have hpdeg := (mem_restrictTotalDegree σ n p).mp hp
    apply generatorPiece_mono g e
      (show E + p.totalDegree * D ≤ C * n + E by
        have hmul := Nat.mul_le_mul hpdeg hDC
        simpa only [Nat.mul_comm, Nat.add_comm] using Nat.add_le_add_left hmul E)
    exact polynomial_mem_generatorPiece g e f A hA hD h1 p
  calc
    Module.finrank k (W24.quotientDegreeFiltration I n)
        ≤ Module.finrank k (generatorPiece g e (C * n + E)) :=
          Submodule.finrank_mono hle
    _ ≤ m * Module.finrank k (restrictTotalDegree τ k (C * n + E)) :=
      finrank_generatorPiece_le g e _
    _ ≤ C * Module.finrank k (restrictTotalDegree τ k (C * n + E)) :=
      Nat.mul_le_mul_right _ hmC
end PiExponentJets.W29
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.AffineTranscendenceDimension
noncomputable section
namespace OAI
namespace PiExponentJets.W24
section Normalization
variable (k B : Type*) [Field k] [CommRing B] [IsDomain B] [Algebra k B]
theorem normalization_trdeg_toNat (s : ℕ)
    (g : MvPolynomial (Fin s) k →ₐ[k] B)
    (hg : Function.Injective g) (hi : g.IsIntegral) :
    (Algebra.trdeg k B).toNat = s := by
  let : Algebra (MvPolynomial (Fin s) k) B := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨hi⟩
  have : Algebra.IsAlgebraic (MvPolynomial (Fin s) k) B :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  have ht := congrArg Cardinal.toNat
    (lift_trdeg_add_eq k (MvPolynomial (Fin s) k) B)
  simpa [trdeg_eq_zero] using ht.symm
theorem finiteType_domain_krullDim_eq_trdeg [Algebra.FiniteType k B] :
    ringKrullDim B = ((Algebra.trdeg k B).toNat : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hfin, hdim⟩ := exists_finite_normalization_with_dimension k B
  rw [hdim, normalization_trdeg_toNat k B s g hg hfin.to_isIntegral]
end Normalization
section AlgebraicTower
variable (k B C : Type*) [Field k] [CommRing B] [IsDomain B]
  [CommRing C] [IsDomain C] [Algebra k B] [Algebra k C] [Algebra B C]
  [IsScalarTower k B C] [FaithfulSMul B C]
theorem trdeg_toNat_eq_of_algebraic_tower [Algebra.IsAlgebraic B C] :
    (Algebra.trdeg k B).toNat = (Algebra.trdeg k C).toNat := by
  have ht := congrArg Cardinal.toNat (lift_trdeg_add_eq k B C)
  simpa only [trdeg_eq_zero, Cardinal.lift_zero, add_zero, Cardinal.toNat_lift] using ht
theorem localization_trdeg_toNat_eq (M : Submonoid B) [IsLocalization M C] :
    (Algebra.trdeg k B).toNat = (Algebra.trdeg k C).toNat := by
  have : Algebra.IsAlgebraic B C := IsLocalization.isAlgebraic C M
  exact trdeg_toNat_eq_of_algebraic_tower k B C
end AlgebraicTower
variable (k F B C : Type*) [Field k] [Field F] [CommRing B] [IsDomain B]
  [CommRing C] [IsDomain C] [Algebra k F] [Algebra k B] [Algebra k C]
  [Algebra B C] [Algebra F C] [IsScalarTower k B C] [IsScalarTower k F C]
  [FaithfulSMul B C] [Algebra.FiniteType k B] [Algebra.FiniteType F C]
theorem coefficient_localization_dimension
    (M : Submonoid B) [IsLocalization M C]
    (hF : Algebra.trdeg k F < Cardinal.aleph0) :
    ringKrullDim C + ((Algebra.trdeg k F).toNat : WithBot ℕ∞) = ringKrullDim B := by
  have hFC : Algebra.trdeg F C < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType (R := F) (S := C)
  have ht := congrArg Cardinal.toNat (lift_trdeg_add_eq k F C)
  rw [Cardinal.toNat_lift_add_lift hF hFC, Cardinal.toNat_lift] at ht
  have hl := localization_trdeg_toNat_eq k B C M
  rw [finiteType_domain_krullDim_eq_trdeg F C,
    finiteType_domain_krullDim_eq_trdeg k B, hl, ← ht, Nat.cast_add]
  exact add_comm _ _
end PiExponentJets.W24
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.AffineResidueTranscendence
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.W24
open scoped nonZeroDivisors
theorem trdeg_lt_aleph0_of_algebraic_tower
    (k B C : Type*) [Field k] [CommRing B] [IsDomain B]
    [CommRing C] [IsDomain C] [Algebra k B] [Algebra k C] [Algebra B C]
    [IsScalarTower k B C] [FaithfulSMul B C] [Algebra.IsAlgebraic B C]
    (hB : Algebra.trdeg k B < Cardinal.aleph0) :
    Algebra.trdeg k C < Cardinal.aleph0 := by
  have ht := lift_trdeg_add_eq k B C
  simp only [trdeg_eq_zero, Cardinal.lift_zero, add_zero] at ht
  have hlt := Cardinal.lift_lt_aleph0.mpr hB
  rw [ht] at hlt
  exact Cardinal.lift_lt_aleph0.mp hlt
theorem affine_prime_quotient_dimension_eq_residue_trdeg
    (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime] :
    ringKrullDim (A ⧸ Q) = ((Algebra.trdeg k Q.ResidueField).toNat : WithBot ℕ∞) := by
  have : FaithfulSMul (A ⧸ Q) Q.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      Q.injective_algebraMap_quotient_residueField
  rw [finiteType_domain_krullDim_eq_trdeg k (A ⧸ Q),
    localization_trdeg_toNat_eq k (A ⧸ Q) Q.ResidueField (nonZeroDivisors (A ⧸ Q))]
theorem affine_prime_quotient_dimension_eq_basis_card
    (k A β : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime]
    (b : β → Q.ResidueField) (hb : IsTranscendenceBasis k b) :
    ringKrullDim (A ⧸ Q) = (Nat.card β : WithBot ℕ∞) := by
  have ht := congrArg Cardinal.toNat hb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.toNat_lift] at ht
  rw [affine_prime_quotient_dimension_eq_residue_trdeg k A Q, ← ht]
  rfl
theorem rational_coefficient_trdeg_toNat (k β : Type*) [Field k] :
    (Algebra.trdeg k (FractionRing (MvPolynomial β k))).toNat = Nat.card β := by
  rw [← localization_trdeg_toNat_eq k (MvPolynomial β k)
    (FractionRing (MvPolynomial β k)) (nonZeroDivisors (MvPolynomial β k))]
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.toNat_lift, Nat.card]
theorem rational_coefficient_trdeg_lt_aleph0
    (k β : Type*) [Field k] [Finite β] :
    Algebra.trdeg k (FractionRing (MvPolynomial β k)) < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (MvPolynomial β k) (FractionRing (MvPolynomial β k)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial β k))
  apply trdeg_lt_aleph0_of_algebraic_tower k (MvPolynomial β k)
    (FractionRing (MvPolynomial β k))
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_lt_aleph0,
    Cardinal.mk_lt_aleph0]
theorem coefficient_trdeg_eq_prime_quotient_dimension
    (k A β : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime]
    (b : β → Q.ResidueField) (hb : IsTranscendenceBasis k b) :
    ((Algebra.trdeg k (FractionRing (MvPolynomial β k))).toNat : WithBot ℕ∞) =
      ringKrullDim (A ⧸ Q) := by
  rw [rational_coefficient_trdeg_toNat k β,
    affine_prime_quotient_dimension_eq_basis_card k A β Q b hb]
end PiExponentJets.W24
end
end OAI
end

-- OAI.NumberTheory.Jacobsthal.Siegel.HomogeneousDeformation
noncomputable section
namespace OAI
namespace Erdos970
section
section
open scoped BigOperators
namespace WeightedTorusJets
open MvPolynomial
variable {σ R S : Type*} [CommRing R] [CommRing S]
end WeightedTorusJets
open Module
namespace WeightedTorusJets
noncomputable def homogeneousMonomialBasis (σ R : Type*) [CommSemiring R] (n : ℕ) :
    Basis {m : σ →₀ ℕ // m.degree = n} R (MvPolynomial.homogeneousSubmodule σ R n) :=
  (MvPolynomial.basisRestrictSupport R {m : σ →₀ ℕ | m.degree = n}).map
    (LinearEquiv.ofEq _ _
      (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (σ := σ) (R := R) n).symm)
end WeightedTorusJets
open MvPolynomial
noncomputable section
namespace WeightedTorusJets.Geometry.GradedQuotient
variable {K σ : Type*} [Field K]
def degreePiece (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    Submodule K (MvPolynomial σ K ⧸ I) :=
  (homogeneousSubmodule σ K n).map (Ideal.Quotient.mkₐ K I).toLinearMap
end WeightedTorusJets.Geometry.GradedQuotient
namespace WeightedTorusJets.Geometry.GradedQuotient
variable {K σ : Type*} [CommRing K]
local instance ddLocal417x106z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem homogeneousComponent_mul_of_le {f g : MvPolynomial σ K} {d n : ℕ}
    (hf : f.IsHomogeneous d) (hdn : d ≤ n) :
    homogeneousComponent n (f * g) = f * homogeneousComponent (n - d) g := by
  have h := DirectSum.coe_decompose_mul_of_left_mem_of_le
    (homogeneousSubmodule σ K) (b := g) hf hdn
  change (decomposition.decompose' (f * g) n : MvPolynomial σ K) =
    f * (decomposition.decompose' g (n - d) : MvPolynomial σ K) at h
  simpa only [decomposition.decompose'_apply] using h
theorem homogeneousComponent_mul_of_lt {f g : MvPolynomial σ K} {d n : ℕ}
    (hf : f.IsHomogeneous d) (hnd : n < d) :
    homogeneousComponent n (f * g) = 0 := by
  have h := DirectSum.coe_decompose_mul_of_left_mem_of_not_le
    (homogeneousSubmodule σ K) (b := g) hf (Nat.not_le.mpr hnd)
  change (decomposition.decompose' (f * g) n : MvPolynomial σ K) = 0 at h
  simpa only [decomposition.decompose'_apply] using h
end WeightedTorusJets.Geometry.GradedQuotient
namespace WeightedTorusJets
open MvPolynomial
end WeightedTorusJets
namespace WeightedTorusJets
open MvPolynomial Geometry.GradedQuotient
end WeightedTorusJets
namespace WeightedTorusJets.Geometry
theorem finrank_homogeneousSubmodule {σ K : Type*} [Fintype σ] [Field K] (n : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule σ K n) =
      (Fintype.card σ + n - 1).choose n := by
  classical
  let e : Sym σ n ≃ {d : σ →₀ ℕ // d.degree = n} := Sym.equivNatSum σ n
  let : Fintype {d : σ →₀ ℕ // d.degree = n} := Fintype.ofEquiv (Sym σ n) e
  rw [Module.finrank_eq_card_basis (WeightedTorusJets.homogeneousMonomialBasis σ K n)]
  exact (Fintype.card_congr e).symm.trans (Sym.card_sym_eq_choose n)
end WeightedTorusJets.Geometry
namespace WeightedTorusJets
open MvPolynomial
end WeightedTorusJets
namespace WeightedTorusJets
open MvPolynomial Geometry.GradedQuotient
end WeightedTorusJets
noncomputable section
open scoped BigOperators DirectSum
open MvPolynomial
namespace WeightedTorusJets.Geometry
local instance ddLocal417x330z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
open MvPolynomial
open scoped DirectSum
variable {K σ : Type*} [Field K] [Finite σ]
open MvPolynomial
open MvPolynomial
open MvPolynomial
local instance ddLocal417x536z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
end WeightedTorusJets.Geometry
end
end
end
end
end Erdos970
end OAI
end

-- OAI.NumberTheory.Jacobsthal.Siegel.DegreeMap
noncomputable section
namespace OAI
namespace Erdos970
section
section
section
noncomputable section
namespace WeightedTorusJets.Geometry.GradedQuotient
open MvPolynomial
variable {K σ : Type*} [Field K]
local instance ddLocal418x11z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def degreeMap {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) (n : ℕ) :
    degreePiece I n →ₗ[K] degreePiece J n where
  toFun x := ⟨Ideal.Quotient.factorₐ K hIJ x, by
    rcases x.property with ⟨p, hp, hpx⟩
    exact ⟨p, hp, by rw [← hpx]; rfl⟩⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)
theorem degreeMap_surjective {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) (n : ℕ) :
    Function.Surjective (degreeMap hIJ n) := by
  rintro ⟨x, p, hp, rfl⟩
  exact ⟨⟨Ideal.Quotient.mk I p, p, hp, rfl⟩, rfl⟩
def degreeMul (I : Ideal (MvPolynomial σ K)) {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (n : ℕ) : degreePiece I n →ₗ[K] degreePiece I (d + n) where
  toFun x := ⟨Ideal.Quotient.mk I f * x, by
    rcases x.property with ⟨p, hp, hpx⟩
    refine ⟨f * p, hf.mul hp, ?_⟩
    change Ideal.Quotient.mk I (f * p) = _
    change Ideal.Quotient.mk I p = _ at hpx
    rw [map_mul, hpx]⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' a x := Subtype.ext (mul_smul_comm _ _ _)
theorem homogeneous_mem_sup_span_iff
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f p : MvPolynomial σ K} {d n : ℕ} (hf : f.IsHomogeneous d)
    (hp : p.IsHomogeneous n) (hdn : d ≤ n) :
    p ∈ I ⊔ Ideal.span {f} ↔
      ∃ g : MvPolynomial σ K, g.IsHomogeneous (n - d) ∧ p - f * g ∈ I := by
  constructor
  · intro h
    obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp (by
      simpa only [sup_comm] using h)
    rw [mul_comm a f] at hab
    refine ⟨homogeneousComponent (n - d) a, homogeneousComponent_isHomogeneous _ _, ?_⟩
    have heq : p - f * homogeneousComponent (n - d) a = homogeneousComponent n b := by
      conv_lhs => lhs; rw [← homogeneousComponent_eq_self hp, ← hab]
      rw [map_add, homogeneousComponent_mul_of_le hf hdn]
      simp
    rw [heq]
    exact homogeneousComponent_mem_of_mem hI hb n
  · rintro ⟨g, _, hpg⟩
    rw [← sub_add_cancel p (f * g)]
    exact Ideal.add_mem _ ((le_sup_left : I ≤ I ⊔ Ideal.span {f}) hpg)
      ((le_sup_right : Ideal.span {f} ≤ I ⊔ Ideal.span {f})
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton f))))
theorem homogeneous_mem_sup_span_iff_of_lt
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f p : MvPolynomial σ K} {d n : ℕ} (hf : f.IsHomogeneous d)
    (hp : p.IsHomogeneous n) (hnd : n < d) :
    p ∈ I ⊔ Ideal.span {f} ↔ p ∈ I := by
  constructor
  · intro h
    obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp (by
      simpa only [sup_comm] using h)
    rw [mul_comm a f] at hab
    have heq : p = homogeneousComponent n b := by
      rw [← homogeneousComponent_eq_self hp, ← hab, map_add,
        homogeneousComponent_mul_of_lt hf hnd, zero_add]
    rw [heq]
    exact homogeneousComponent_mem_of_mem hI hb n
  · exact fun hpI => (le_sup_left : I ≤ I ⊔ Ideal.span {f}) hpI
theorem ker_degreeMap_eq_range_degreeMul
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    LinearMap.ker (degreeMap (le_sup_left : I ≤ I ⊔ Ideal.span {f}) (d + n)) =
      LinearMap.range (degreeMul I hf n) := by
  ext x
  rcases x with ⟨x, p, hp, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hpJ : p ∈ I ⊔ Ideal.span {f} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h)
    obtain ⟨g, hg, hpg⟩ := (homogeneous_mem_sup_span_iff hI hf hp (Nat.le_add_right d n)).mp hpJ
    have hgn : g.IsHomogeneous n := by simpa using hg
    refine ⟨⟨Ideal.Quotient.mk I g, g, hgn, rfl⟩, Subtype.ext ?_⟩
    change Ideal.Quotient.mk I f * Ideal.Quotient.mk I g = Ideal.Quotient.mk I p
    rw [← map_mul]
    exact (Ideal.Quotient.eq.mpr hpg).symm
  · rintro ⟨y, hy⟩
    rw [← hy]
    apply Subtype.ext
    change Ideal.Quotient.factorₐ K _ (Ideal.Quotient.mk I f * (y : MvPolynomial σ K ⧸ I)) = 0
    rw [map_mul]
    have hfJ : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : Ideal.span {f} ≤ I ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton f)))
    change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) f * _ = 0
    rw [hfJ, zero_mul]
def degreeCokernelEquiv
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    (degreePiece I (d + n) ⧸ LinearMap.range (degreeMul I hf n)) ≃ₗ[K]
      degreePiece (I ⊔ Ideal.span {f}) (d + n) :=
  (Submodule.quotEquivOfEq _ _ (ker_degreeMap_eq_range_degreeMul hI hf n).symm).trans
    ((degreeMap (le_sup_left : I ≤ I ⊔ Ideal.span {f}) (d + n)).quotKerEquivOfSurjective
      (degreeMap_surjective _ _))
instance degreePiece_finite [Finite σ] (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    Module.Finite K (degreePiece I n) :=
  Module.Finite.of_fg ((homogeneousSubmodule_fg σ K n).map _)
theorem degreeMap_injective_of_lt
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d n : ℕ} (hf : f.IsHomogeneous d) (hnd : n < d) :
    Function.Injective (degreeMap (le_sup_left : I ≤ I ⊔ Ideal.span {f}) n) := by
  apply LinearMap.ker_eq_bot.mp
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hx
    rcases x with ⟨x, p, hp, rfl⟩
    apply Subtype.ext
    change Ideal.Quotient.mk I p = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (homogeneous_mem_sup_span_iff_of_lt hI hf hp hnd).mp
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hx)
  · rintro rfl
    exact map_zero _
def degreeEquivOfLt
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d n : ℕ} (hf : f.IsHomogeneous d) (hnd : n < d) :
    degreePiece I n ≃ₗ[K] degreePiece (I ⊔ Ideal.span {f}) n :=
  LinearEquiv.ofBijective (degreeMap le_sup_left n)
    ⟨degreeMap_injective_of_lt hI hf hnd, degreeMap_surjective _ _⟩
end WeightedTorusJets.Geometry.GradedQuotient
namespace WeightedTorusJets.Geometry.GradedQuotient
open MvPolynomial
variable {K σ : Type*} [Field K]
local instance ddLocal418x189z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
noncomputable def quotientMulColon (I : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    (MvPolynomial σ K ⧸ I.colon {f}) →ₗ[K] (MvPolynomial σ K ⧸ I) :=
  ((I.colon {f}).restrictScalars K).mapQ (I.restrictScalars K)
    (LinearMap.mul K (MvPolynomial σ K) f) (by
      intro p hp
      change f * p ∈ I
      change p ∈ I.colon {f} at hp
      simpa only [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] using hp)
theorem quotientMulColon_mk (I : Ideal (MvPolynomial σ K)) (f p : MvPolynomial σ K) :
    quotientMulColon I f (Ideal.Quotient.mk (I.colon {f}) p) =
      Ideal.Quotient.mk I (f * p) := rfl
theorem quotientMulColon_injective (I : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    Function.Injective (quotientMulColon I f) := by
  apply LinearMap.ker_eq_bot.mp
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotientMulColon_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] using hx
  · rintro rfl
    exact map_zero _
noncomputable def degreeMulColon (I : Ideal (MvPolynomial σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    degreePiece (I.colon {f}) n →ₗ[K] degreePiece I (d + n) where
  toFun x := ⟨quotientMulColon I f x, by
    rcases x.property with ⟨p, hp, hpx⟩
    refine ⟨f * p, hf.mul hp, ?_⟩
    rw [← hpx]
    rfl⟩
  map_add' x y := Subtype.ext (map_add (quotientMulColon I f)
    (x : MvPolynomial σ K ⧸ I.colon {f}) (y : MvPolynomial σ K ⧸ I.colon {f}))
  map_smul' a x := Subtype.ext (map_smul (quotientMulColon I f) a
    (x : MvPolynomial σ K ⧸ I.colon {f}))
theorem degreeMulColon_injective (I : Ideal (MvPolynomial σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    Function.Injective (degreeMulColon I hf n) := by
  intro x y hxy
  apply Subtype.ext
  exact quotientMulColon_injective I f (congrArg Subtype.val hxy)
theorem degreeMulColon_comp_degreeMap (I : Ideal (MvPolynomial σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    (degreeMulColon I hf n).comp (degreeMap (Ideal.le_colon : I ≤ I.colon {f}) n) =
      degreeMul I hf n := by
  ext x
  rcases x with ⟨x, p, hp, rfl⟩
  exact map_mul (Ideal.Quotient.mk I) f p
theorem range_degreeMulColon (I : Ideal (MvPolynomial σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    LinearMap.range (degreeMulColon I hf n) = LinearMap.range (degreeMul I hf n) := by
  rw [← degreeMulColon_comp_degreeMap I hf n, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (degreeMap_surjective _ _), Submodule.map_top]
theorem colon_isHomogeneous {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (I.colon {f}).IsHomogeneous (homogeneousSubmodule σ K) := by
  intro n p hp
  change (decomposition.decompose' p n : MvPolynomial σ K) ∈ I.colon {f}
  rw [decomposition.decompose'_apply, Submodule.mem_colon_singleton]
  change homogeneousComponent n p * f ∈ I
  have hfp : f * p ∈ I := by
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] using hp
  have h := homogeneousComponent_mem_of_mem hI hfp (d + n)
  rw [homogeneousComponent_mul_of_le hf (Nat.le_add_right d n), Nat.add_sub_cancel_left] at h
  simpa only [mul_comm] using h
theorem finrank_degreePiece_sup_span_add_colon [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (n : ℕ) :
    Module.finrank K (degreePiece (I ⊔ Ideal.span {f}) n) +
        (if d ≤ n then Module.finrank K (degreePiece (I.colon {f}) (n - d)) else 0) =
      Module.finrank K (degreePiece I n) := by
  split_ifs with hdn
  · have h := (LinearMap.range (degreeMul I hf (n - d))).finrank_quotient_add_finrank
    rw [(degreeCokernelEquiv hI hf (n - d)).finrank_eq,
      ← range_degreeMulColon I hf (n - d),
      LinearMap.finrank_range_of_inj (degreeMulColon_injective I hf (n - d))] at h
    have hindex : d + (n - d) = n := by omega
    rw [hindex] at h
    exact h
  · simpa using (degreeEquivOfLt hI hf (Nat.lt_of_not_ge hdn)).finrank_eq.symm
end WeightedTorusJets.Geometry.GradedQuotient
namespace WeightedTorusJets.Geometry.GradedQuotient
open MvPolynomial
theorem degreePiece_eq_bot_of_variables_mem {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ i : σ, X i ∈ I)
    {n : ℕ} (hn : 0 < n) : degreePiece I n = ⊥ := by
  have hvars : idealOfVars σ K ≤ I := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hI i)
  apply le_antisymm _ bot_le
  rintro x ⟨p, hp, rfl⟩
  change Ideal.Quotient.mk I p = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply hvars
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff']
  intro a ha
  exact hp.coeff_eq_zero (by omega)
theorem finrank_degreePiece_eq_zero_of_variables_mem {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ i : σ, X i ∈ I)
    {n : ℕ} (hn : 0 < n) : Module.finrank K (degreePiece I n) = 0 := by
  rw [degreePiece_eq_bot_of_variables_mem I hI hn, finrank_bot]
end WeightedTorusJets.Geometry.GradedQuotient
open scoped BigOperators
namespace WeightedTorusJets.Geometry
variable {R : Type*} [CommRing R]
abbrev ddHilbertRational := fun S : PowerSeries R ↦
  ∃ d : ℕ, ∃ p : Polynomial R,
    ((1 : PowerSeries R) - PowerSeries.X) ^ d * S = (p : PowerSeries R)
theorem HilbertRational.polynomial (p : Polynomial R) :
    (ddHilbertRational) (p : PowerSeries R) := ⟨0, p, by simp⟩
theorem HilbertRational.add {S T : PowerSeries R}
    (hS : (ddHilbertRational) S) (hT : (ddHilbertRational) T) : (ddHilbertRational) (S + T) := by
  obtain ⟨d, p, hp⟩ := hS
  obtain ⟨e, q, hq⟩ := hT
  refine ⟨d + e, (1 - Polynomial.X) ^ e * p + (1 - Polynomial.X) ^ d * q, ?_⟩
  push_cast
  rw [pow_add, mul_add]
  calc
    _ = (1 - PowerSeries.X) ^ e * ((1 - PowerSeries.X) ^ d * S) +
        (1 - PowerSeries.X) ^ d * ((1 - PowerSeries.X) ^ e * T) := by ring
    _ = _ := by rw [hp, hq]
theorem HilbertRational.X_mul {S : PowerSeries R} (hS : (ddHilbertRational) S) :
    (ddHilbertRational) (PowerSeries.X * S) := by
  obtain ⟨d, p, hp⟩ := hS
  refine ⟨d, Polynomial.X * p, ?_⟩
  push_cast
  calc
    _ = PowerSeries.X * ((1 - PowerSeries.X) ^ d * S) := by ring
    _ = _ := by rw [hp]
theorem HilbertRational.of_eq_add_X_mul_self {S T : PowerSeries R}
    (hT : (ddHilbertRational) T) (hST : S = T + PowerSeries.X * S) : (ddHilbertRational) S := by
  obtain ⟨d, p, hp⟩ := hT
  have hclear : (1 - PowerSeries.X) * S = T := by
    rw [sub_mul, one_mul]
    exact sub_eq_iff_eq_add.mpr hST
  refine ⟨d + 1, p, ?_⟩
  rw [pow_succ, mul_assoc, hclear, hp]
theorem HilbertRational.exists_mul_invOneSubPow {S : PowerSeries R}
    (hS : (ddHilbertRational) S) :
    ∃ p : Polynomial R, ∃ d : ℕ, S = p * PowerSeries.invOneSubPow R d := by
  obtain ⟨d, p, hp⟩ := hS
  refine ⟨p, d, ?_⟩
  calc
    S = ((PowerSeries.invOneSubPow R d).val * (1 - PowerSeries.X) ^ d) * S := by
      rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, one_mul]
    _ = (PowerSeries.invOneSubPow R d).val * p := by rw [mul_assoc, hp]
    _ = _ := mul_comm _ _
theorem hilbertRational_of_noetherian_recurrence
    {A : Type*} [PartialOrder A] [WellFoundedGT A]
    (H : A → PowerSeries R) (P : A → Prop)
    (hstep : ∀ I, P I → (ddHilbertRational) (H I) ∨
      ∃ J K, I < J ∧ I ≤ K ∧ P J ∧ P K ∧
        H I = H J + PowerSeries.X * H K) :
    ∀ I, P I → (ddHilbertRational) (H I) := by
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro hI
    rcases hstep I hI with h | ⟨J, K, hIJ, hIK, hJ, hK, hrec⟩
    · exact h
    have hJrat := ih J hIJ hJ
    rcases hIK.eq_or_lt with hKeq | hKlt
    · subst K
      exact HilbertRational.of_eq_add_X_mul_self hJrat hrec
    · rw [hrec]
      exact HilbertRational.add hJrat (HilbertRational.X_mul (ih K hKlt hK))
end WeightedTorusJets.Geometry
open scoped BigOperators
namespace Polynomial
open Polynomial
variable {F : Type*} [Field F] [CharZero F]
end Polynomial
end
end
end
end
end Erdos970
end OAI
end

-- OAI.NumberTheory.Jacobsthal.Siegel.HilbertSeries
noncomputable section
namespace OAI
namespace Erdos970
section
section
section
open MvPolynomial
noncomputable section
open scoped BigOperators
open scoped BigOperators
namespace PowerSeries
open PowerSeries
variable {F : Type*} [Field F]
end PowerSeries
namespace WeightedTorusJets.Geometry.GradedQuotient
open MvPolynomial
variable {K σ : Type*} [Field K] [Finite σ]
local instance ddLocal419x56z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
noncomputable def hilbertSeries (I : Ideal (MvPolynomial σ K)) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (Module.finrank K (degreePiece I n) : ℚ)
theorem hilbertSeries_eq_add_X_mul_colon {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) (i : σ) :
    hilbertSeries I = hilbertSeries (I ⊔ Ideal.span {X i}) +
      PowerSeries.X * hilbertSeries (I.colon {X i}) := by
  ext n
  rw [map_add, ← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul']
  simp only [hilbertSeries, PowerSeries.coeff_mk]
  have h := finrank_degreePiece_sup_span_add_colon hI (isHomogeneous_X K i) n
  split_ifs with hn
  · rw [ite_eq_left hn] at h
    exact_mod_cast h.symm
  · rw [ite_eq_right hn, add_zero] at h
    simpa only [add_zero] using congrArg (Nat.cast : ℕ → ℚ) h.symm
theorem exists_hilbertSeries_numerator (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    ∃ d : ℕ, ∃ p : Polynomial ℚ,
      (1 - PowerSeries.X) ^ d * hilbertSeries I = (p : PowerSeries ℚ) := by
  apply hilbertRational_of_noetherian_recurrence hilbertSeries
    (fun J ↦ J.IsHomogeneous (homogeneousSubmodule σ K)) ?_ I hI
  intro J hJ
  by_cases hvars : ∀ i : σ, X i ∈ J
  · left
    have hconstant : hilbertSeries J =
        (Polynomial.C (Module.finrank K (degreePiece J 0) : ℚ) : PowerSeries ℚ) := by
      ext n
      cases n with
      | zero => simp [hilbertSeries]
      | succ n =>
        simp [hilbertSeries, finrank_degreePiece_eq_zero_of_variables_mem J hvars (Nat.succ_pos n)]
    rw [hconstant]
    exact HilbertRational.polynomial _
  · right
    push Not at hvars
    obtain ⟨i, hi⟩ := hvars
    refine ⟨J ⊔ Ideal.span {X i}, J.colon {X i}, ?_, Ideal.le_colon,
      ?_, colon_isHomogeneous hJ (isHomogeneous_X K i),
      hilbertSeries_eq_add_X_mul_colon hJ i⟩
    · refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      apply hi
      rw [heq]
      exact (le_sup_right : Ideal.span {X i} ≤ J ⊔ Ideal.span {X i})
        (Ideal.subset_span (Set.mem_singleton (X i)))
    · apply hJ.sup
      apply Ideal.homogeneous_span
      intro f hf
      rcases hf with rfl
      exact ⟨1, isHomogeneous_X K i⟩
theorem exists_hilbertSeries_eq_mul_invOneSubPow (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    ∃ p : Polynomial ℚ, ∃ d : ℕ,
      hilbertSeries I = p * PowerSeries.invOneSubPow ℚ d :=
  HilbertRational.exists_mul_invOneSubPow (exists_hilbertSeries_numerator I hI)
theorem existsUnique_hilbertPolynomial (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    ∃! P : Polynomial ℚ, ∃ N : ℕ, ∀ n > N,
      (Module.finrank K (degreePiece I n) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨p, d, hpd⟩ := exists_hilbertSeries_eq_mul_invOneSubPow I hI
  have h := Polynomial.existsUnique_hilbertPoly p d
  simpa only [← hpd, hilbertSeries, PowerSeries.coeff_mk] using h
noncomputable def hilbertPolynomial (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) : Polynomial ℚ :=
  (existsUnique_hilbertPolynomial I hI).choose
end WeightedTorusJets.Geometry.GradedQuotient
open Filter
namespace WeightedTorusJets.Geometry
theorem leadingCoeff_pos_of_eventually_nat_eval_nonneg (P : Polynomial ℚ) (hP : P ≠ 0)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ P.eval (n : ℚ)) : 0 < P.leadingCoeff := by
  by_contra h
  have hneg : P.leadingCoeff < 0 :=
    lt_of_le_of_ne (le_of_not_gt h) (Polynomial.leadingCoeff_ne_zero.mpr hP)
  by_cases hdeg : 0 < P.degree
  · have hlim : Tendsto (fun n : ℕ => P.eval (n : ℚ)) atTop atBot :=
      (P.tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg.le).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn, hn'⟩ := (hpos.and (hlim.eventually_lt_atBot 0)).exists
    exact hn'.not_ge hn
  · obtain ⟨n, hn⟩ := hpos.exists
    have hconst : P.eval (n : ℚ) = P.leadingCoeff := by
      rw [Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hdeg)]
      simp
    exact hneg.not_ge (hconst ▸ hn)
end WeightedTorusJets.Geometry
open scoped BigOperators
namespace WeightedTorusJets.Geometry
end WeightedTorusJets.Geometry
namespace WeightedTorusJets.Geometry.GradedQuotient
open MvPolynomial Filter
local instance ddLocal419x233z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
end WeightedTorusJets.Geometry.GradedQuotient
namespace WeightedTorusJets.Geometry.GradedQuotient
open MvPolynomial
variable {K σ : Type*} [Field K] [Finite σ]
local instance ddLocal419x279z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
end WeightedTorusJets.Geometry.GradedQuotient
end
end
section
namespace WeightedTorusJets
open DirectSum
variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M]
  (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
  (ℳ : ℕ → Submodule K M) [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul 𝒜 ℳ]
theorem decompose_smul_of_homogeneous_right (r : A) {m : M} {j : ℕ}
    (hm : m ∈ ℳ j) (i : ℕ) :
    (decompose ℳ (r • m) (i + j) : M) = (decompose 𝒜 r i : A) • m := by
  refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ r
  · simp
  · intro k a
    have ham : (a : A) • m ∈ ℳ (k + j) := by
      simpa only [vadd_eq_add] using SetLike.GradedSMul.smul_mem a.2 hm
    by_cases hki : k = i
    · subst k
      rw [decompose_of_mem_same ℳ ham,
        decompose_of_mem_same 𝒜 a.2]
    · rw [decompose_of_mem_ne ℳ ham
        (by omega : k + j ≠ i + j), decompose_of_mem_ne 𝒜 a.2 hki, zero_smul]
  · intro r s hr hs
    simpa only [add_smul, decompose_add, DirectSum.add_apply, Submodule.coe_add] using
      congrArg₂ (· + ·) hr hs
theorem homogeneous_component_smul_mem (N : Submodule A M) (hN : N.IsHomogeneous ℳ)
    {r : A} (hr : ∀ m : M, r • m ∈ N) (i : ℕ) (m : M) :
    (decompose 𝒜 r i : A) • m ∈ N := by
  refine DirectSum.Decomposition.inductionOn ℳ ?_ ?_ ?_ m
  · simp
  · intro j m
    rw [← decompose_smul_of_homogeneous_right 𝒜 ℳ r m.2 i]
    exact hN (i + j) (hr m)
  · intro m n hm hn
    simpa only [smul_add] using N.add_mem hm hn
theorem exists_homogeneous_annihilator_of_annihilator
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ)
    {r : A} (hr0 : r ≠ 0) (hr : ∀ m : M, r • m ∈ N) :
    ∃ s : A, s ≠ 0 ∧ (∃ i : ℕ, s ∈ 𝒜 i) ∧ ∀ m : M, s • m ∈ N := by
  classical
  have hex : ∃ i : ℕ, (decompose 𝒜 r i : A) ≠ 0 := by
    by_contra! h
    apply hr0
    rw [← sum_support_decompose 𝒜 r]
    exact Finset.sum_eq_zero (fun i _ => h i)
  obtain ⟨i, hi⟩ := hex
  exact ⟨decompose 𝒜 r i, hi, ⟨i, (decompose 𝒜 r i).2⟩,
    homogeneous_component_smul_mem 𝒜 ℳ N hN hr i⟩
theorem exists_homogeneous_annihilator_of_rank_zero [IsDomain A]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) [Module.Finite A (M ⧸ N)]
    (hrank : Module.rank A (M ⧸ N) = 0) :
    ∃ s : A, s ≠ 0 ∧ (∃ i : ℕ, s ∈ 𝒜 i) ∧ ∀ m : M, s • m ∈ N := by
  have ht : Module.IsTorsion A (M ⧸ N) := by
    intro x
    obtain ⟨r, hr, hx⟩ := rank_eq_zero_iff.mp hrank x
    exact ⟨⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩, hx⟩
  obtain ⟨r, hr, hr0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  apply exists_homogeneous_annihilator_of_annihilator 𝒜 ℳ N hN
    (mem_nonZeroDivisors_iff_ne_zero.mp hr0)
  apply (Module.isTorsionBy_quotient_iff N r).mp
  intro x
  exact Submodule.mem_annihilator.mp hr x Submodule.mem_top
include 𝒜 in
theorem decompose_smul_mem_of_homogeneous (N : Submodule A M)
    (r : A) {m : M} (hm : SetLike.IsHomogeneousElem ℳ m) (hNm : m ∈ N) (j : ℕ) :
    (decompose ℳ (r • m) j : M) ∈ N := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 r, Finset.sum_smul,
    decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  apply N.sum_mem
  intro k _
  obtain ⟨i, hi⟩ := hm
  have hki : (decompose 𝒜 r k : A) • m ∈ ℳ (k + i) := by
    simpa only [vadd_eq_add] using
      SetLike.GradedSMul.smul_mem (decompose 𝒜 r k).2 hi
  by_cases h : k + i = j
  · subst j
    rw [decompose_of_mem_same ℳ hki]
    exact N.smul_mem _ hNm
  · rw [decompose_of_mem_ne ℳ hki h]
    exact N.zero_mem
include 𝒜 in
theorem homogeneous_submodule_span (s : Set M)
    (hs : ∀ m ∈ s, SetLike.IsHomogeneousElem ℳ m) :
    (Submodule.span A s).IsHomogeneous ℳ := by
  rintro i m hm
  rw [Finsupp.span_eq_range_linearCombination, LinearMap.mem_range] at hm
  obtain ⟨c, rfl⟩ := hm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, decompose_sum,
    DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  apply Submodule.sum_mem
  intro z _
  exact decompose_smul_mem_of_homogeneous 𝒜 ℳ _ (c z) (hs z z.2)
    (Submodule.subset_span z.2) i
variable [IsScalarTower K A M]
omit [GradedAlgebra 𝒜] [DirectSum.Decomposition ℳ] in
theorem homogeneous_coefficients_sum_mem {r D n : ℕ} (v : Fin r → M)
    (hv : ∀ i, v i ∈ ℳ D) (hn : D ≤ n) (c : Fin r → 𝒜 (n - D)) :
    (∑ i, (c i : A) • v i) ∈
      (ℳ n ⊓ (Submodule.span A (Set.range v)).restrictScalars K) := by
  constructor
  · apply Submodule.sum_mem
    intro i _
    simpa only [vadd_eq_add, Nat.sub_add_cancel hn] using
      SetLike.GradedSMul.smul_mem (c i).2 (hv i)
  · apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
omit [IsScalarTower K A M] in
theorem exists_homogeneous_coefficients {r D n : ℕ} (v : Fin r → M)
    (hv : ∀ i, v i ∈ ℳ D) (hn : D ≤ n) (y : M)
    (hy : y ∈ ℳ n) (hyspan : y ∈ Submodule.span A (Set.range v)) :
    ∃ c : Fin r → 𝒜 (n - D), (∑ i, (c i : A) • v i) = y := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hyspan
  refine ⟨fun i => decompose 𝒜 (c i) (n - D), ?_⟩
  have hp := congrArg (fun z : M => (decompose ℳ z n : M)) hc
  rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    decompose_of_mem_same ℳ hy] at hp
  convert hp using 1
  apply Finset.sum_congr rfl
  intro i _
  have h := (decompose_smul_of_homogeneous_right 𝒜 ℳ (c i) (hv i) (n - D)).symm
  rw [Nat.sub_add_cancel hn] at h
  exact h
end WeightedTorusJets
open scoped BigOperators
end
end
end
end Erdos970
end OAI
end

-- OAI.NumberTheory.Jacobsthal.Siegel.CoefficientSubspaceEquiv
noncomputable section
open Polynomial
namespace OAI
namespace Erdos970
section
section
section
open scoped BigOperators
namespace WeightedTorusJets
variable {K A M ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Fintype ι]
noncomputable def coefficientSubspaceEquiv (C : Submodule K A) (P : Submodule K M)
    (v : ι → M) (hv : LinearIndependent A v)
    (hmem : ∀ c : ι → C, ∑ i, (c i : A) • v i ∈ P)
    (hrep : ∀ y ∈ P, ∃ c : ι → C, ∑ i, (c i : A) • v i = y) :
    (ι → C) ≃ₗ[K] P := by
  let f : (ι → C) →ₗ[K] M :=
    ((Fintype.linearCombination A v).restrictScalars K).comp
      (LinearMap.pi fun i => C.subtype.comp (LinearMap.proj i))
  refine LinearEquiv.ofBijective (f.codRestrict P hmem) ⟨?_, ?_⟩
  · intro c d hcd
    have heq : ∑ i, (c i : A) • v i = ∑ i, (d i : A) • v i :=
      congrArg Subtype.val hcd
    funext i
    exact Subtype.ext (hv.eq_coords_of_eq heq i)
  · intro y
    obtain ⟨c, hc⟩ := hrep y y.property
    exact ⟨c, Subtype.ext hc⟩
@[simp]
theorem coefficientSubspaceEquiv_apply (C : Submodule K A) (P : Submodule K M)
    (v : ι → M) (hv : LinearIndependent A v)
    (hmem : ∀ c : ι → C, ∑ i, (c i : A) • v i ∈ P)
    (hrep : ∀ y ∈ P, ∃ c : ι → C, ∑ i, (c i : A) • v i = y) (c : ι → C) :
    (coefficientSubspaceEquiv C P v hv hmem hrep c : M) = ∑ i, (c i : A) • v i :=
  rfl
theorem finrank_coefficient_subspace (C : Submodule K A) (P : Submodule K M)
    (v : ι → M) (hv : LinearIndependent A v)
    (hmem : ∀ c : ι → C, ∑ i, (c i : A) • v i ∈ P)
    (hrep : ∀ y ∈ P, ∃ c : ι → C, ∑ i, (c i : A) • v i = y) :
    Module.finrank K P = Fintype.card ι * Module.finrank K C := by
  rw [← (coefficientSubspaceEquiv C P v hv hmem hrep).finrank_eq]
  simp [Module.finrank]
end WeightedTorusJets
namespace WeightedTorusJets
theorem finrank_homogeneous_span {K A M : Type*} [Field K] [CommRing A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    (ℳ : ℕ → Submodule K M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {r D n : ℕ} (v : Fin r → M) (hv : ∀ i, v i ∈ ℳ D)
    (hlin : LinearIndependent A v) (hn : D ≤ n) :
    Module.finrank K ↥(ℳ n ⊓ (Submodule.span A (Set.range v)).restrictScalars K) =
      r * Module.finrank K (𝒜 (n - D)) := by
  simpa only [Fintype.card_fin] using finrank_coefficient_subspace (𝒜 (n - D))
    (ℳ n ⊓ (Submodule.span A (Set.range v)).restrictScalars K) v hlin
    (homogeneous_coefficients_sum_mem 𝒜 ℳ v hv hn)
    (fun y hy => exists_homogeneous_coefficients 𝒜 ℳ v hv hn y hy.1 hy.2)
end WeightedTorusJets
open scoped BigOperators DirectSum
namespace WeightedTorusJets.Geometry
theorem exists_finset_homogeneous_span_eq_top
    {A K M : Type*} [CommRing A] [Field K] [AddCommGroup M]
    [Module A M] [Module K M] [Module.Finite A M]
    (𝓜 : ℕ → Submodule K M) [DirectSum.Decomposition 𝓜] :
    ∃ s : Finset M, Submodule.span A (s : Set M) = ⊤ ∧
      ∀ x ∈ s, ∃ n, x ∈ 𝓜 n := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  let t := s.biUnion fun x => (DirectSum.decompose 𝓜 x).support.image
    fun n => (DirectSum.decompose 𝓜 x n : M)
  refine ⟨t, ?_, ?_⟩
  · apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    rw [← DirectSum.sum_support_decompose 𝓜 x]
    apply Submodule.sum_mem
    intro n hn
    apply Submodule.subset_span
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩
  · intro x hx
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨n, (DirectSum.decompose 𝓜 y n).property⟩
theorem exists_homogeneous_generic_basis
    {A K M F N : Type*} [CommRing A] [Field K] [Field F]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module K M]
    [Algebra A F] [IsFractionRing A F] [Module A N] [Module F N]
    [IsScalarTower A F N] [Module.Finite A M]
    (𝓜 : ℕ → Submodule K M) [DirectSum.Decomposition 𝓜]
    (f : M →ₗ[A] N) [IsLocalizedModule (nonZeroDivisors A) f] :
    ∃ v : Fin (Module.finrank F N) → M,
      ∃ b : Module.Basis (Fin (Module.finrank F N)) F N,
        (∀ i, f (v i) = b i) ∧
        (∀ i, ∃ n, v i ∈ 𝓜 n) ∧ LinearIndependent A v := by
  classical
  have : Module.Finite F N :=
    Module.Finite.of_isLocalizedModule (nonZeroDivisors A) (Rₚ := F) f
  have : FaithfulSMul A F :=
    (faithfulSMul_iff_algebraMap_injective A F).mpr (IsFractionRing.injective A F)
  obtain ⟨s, hs, hhom⟩ := exists_finset_homogeneous_span_eq_top (A := A) 𝓜
  have hspan : Submodule.span F (f '' (s : Set M)) = ⊤ :=
    span_eq_top_of_isLocalizedModule F (nonZeroDivisors A) f hs
  let ι := (linearIndepOn_empty F (id : N → N)).extend
    (Set.empty_subset (f '' (s : Set M)))
  let b₀ : Module.Basis ι F N := Module.Basis.ofSpan hspan.ge
  let := Module.Finite.finite_basis b₀
  let := Fintype.ofFinite ι
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let b := b₀.reindex e
  have hpre (i : Fin (Module.finrank F N)) : ∃ x ∈ s, f x = b i := by
    apply Module.Basis.ofSpan_subset hspan.ge
    refine ⟨e.symm i, ?_⟩
    exact (Module.Basis.reindex_apply b₀ e i).symm
  choose v hv hvf using hpre
  refine ⟨v, b, hvf, fun i => hhom _ (hv i), ?_⟩
  have hcomp : f ∘ v = b := funext hvf
  apply LinearIndependent.of_comp f
  rw [hcomp]
  exact b.linearIndependent.restrict_scalars' A
theorem finrank_quotient_span_eq_zero_of_full_rank
    {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] {n : ℕ} {v : Fin n → M}
    (hv : LinearIndependent A v) (hn : n = Module.finrank A M) :
    Module.finrank A (M ⧸ Submodule.span A (Set.range v)) = 0 := by
  have h := (Submodule.span A (Set.range v)).finrank_quotient_add_finrank
  rw [finrank_span_eq_card hv, Fintype.card_fin] at h
  omega
theorem generic_fiber_finrank_eq
    {A M F N : Type*} [CommRing A] [Field F]
    [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Algebra A F] [IsFractionRing A F] [Module A N] [Module F N]
    [IsScalarTower A F N] (f : M →ₗ[A] N)
    [IsLocalizedModule (nonZeroDivisors A) f] :
    Module.finrank F N = Module.finrank A M :=
  (IsLocalization.finrank_eq F (nonZeroDivisors A) le_rfl).trans
    (IsLocalizedModule.finrank_eq (nonZeroDivisors A) f le_rfl)
end WeightedTorusJets.Geometry
open scoped BigOperators
namespace WeightedTorusJets.Geometry
theorem exists_common_degree_independent
    {K A M ι : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [Fintype ι]
    (𝓐 : ℕ → Submodule K A) [GradedAlgebra 𝓐]
    (𝓜 : ℕ → Submodule K M)
    [SetLike.GradedSMul 𝓐 𝓜]
    {a : A} (ha0 : a ≠ 0) (ha1 : a ∈ 𝓐 1)
    {v : ι → M} (hv : LinearIndependent A v)
    (hhom : ∀ i, ∃ n, v i ∈ 𝓜 n) :
    ∃ D : ℕ, ∃ w : ι → M, LinearIndependent A w ∧ ∀ i, w i ∈ 𝓜 D := by
  classical
  choose e he using hhom
  let D := Finset.univ.sup e
  let w := fun i => a ^ (D - e i) • v i
  refine ⟨D, w, ?_, ?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hc' : ∑ j, (c j * a ^ (D - e j)) • v j = 0 := by
      simpa only [mul_smul] using hc
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hc' i)).resolve_right
      (pow_ne_zero _ ha0)
  · intro i
    have hei : e i ≤ D := Finset.le_sup (Finset.mem_univ i)
    have ha : a ^ (D - e i) ∈ 𝓐 (D - e i) := by
      simpa using SetLike.pow_mem_graded (D - e i) ha1
    have hw := SetLike.GradedSMul.smul_mem ha (he i)
    simpa only [vadd_eq_add, Nat.sub_add_cancel hei] using hw
variable {K A M : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [Module.IsTorsionFree A M]
    (𝓐 : ℕ → Submodule K A) (𝓜 : ℕ → Submodule K M)
    [SetLike.GradedSMul 𝓐 𝓜]
theorem finrank_gradedPiece_le_shifted_submodule
    (N : Submodule A M) {b : A} {E : ℕ} (hb0 : b ≠ 0) (hb : b ∈ 𝓐 E)
    (hN : ∀ m : M, b • m ∈ N) (n : ℕ)
    [Module.Finite K (𝓜 (E + n))] :
    Module.finrank K (𝓜 n) ≤
      Module.finrank K ↥((𝓜 (E + n)) ⊓ N.restrictScalars K) := by
  have hle : (𝓜 (E + n)) ⊓ N.restrictScalars K ≤ 𝓜 (E + n) := inf_le_left
  have : Module.Finite K ↥((𝓜 (E + n)) ⊓ N.restrictScalars K) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  let f : 𝓜 n →ₗ[K] ↥((𝓜 (E + n)) ⊓ N.restrictScalars K) :=
    { toFun m := ⟨b • (m : M),
        ⟨by
          change b • (m : M) ∈ 𝓜 (E + n)
          exact SetLike.GradedSMul.smul_mem hb m.property,
          hN m⟩⟩
      map_add' m m' := by ext; exact smul_add b (m : M) m'
      map_smul' c m := by ext; exact smul_comm b c (m : M) }
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y h
  apply Subtype.ext
  exact smul_right_injective M hb0 (congrArg Subtype.val h)
omit [IsDomain A] [Module.IsTorsionFree A M] in
theorem finrank_gradedSubmodule_le
    (N : Submodule A M) (n : ℕ) [Module.Finite K (𝓜 n)] :
    Module.finrank K ↥((𝓜 n) ⊓ N.restrictScalars K) ≤ Module.finrank K (𝓜 n) :=
  Submodule.finrank_mono inf_le_left
end WeightedTorusJets.Geometry
namespace WeightedTorusJets.Geometry
theorem exists_hilbert_finrank_sandwich
    {K A M : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [Module.Finite A M] [Module.IsTorsionFree A M]
    (𝓐 : ℕ → Submodule K A) [GradedAlgebra 𝓐]
    (𝓜 : ℕ → Submodule K M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝓐 𝓜] [∀ n, Module.Finite K (𝓜 n)]
    {a : A} (ha0 : a ≠ 0) (ha1 : a ∈ 𝓐 1)
    (d : ℕ) (hdim : ∀ n, Module.finrank K (𝓐 n) = (n + d).choose d) :
    ∃ D E : ℕ, ∀ n, D ≤ n →
      Module.finrank A M * ((n - D + d).choose d) ≤ Module.finrank K (𝓜 n) ∧
      Module.finrank K (𝓜 n) ≤
        Module.finrank A M * ((n + E - D + d).choose d) := by
  classical
  let f := LocalizedModule.mkLinearMap (nonZeroDivisors A) M
  obtain ⟨v, _, _, hhom, hv⟩ := exists_homogeneous_generic_basis
    (F := FractionRing A) 𝓜 f
  have hr := generic_fiber_finrank_eq (F := FractionRing A) f
  obtain ⟨D, w, hw, hwD⟩ := exists_common_degree_independent 𝓐 𝓜 ha0 ha1 hv hhom
  let N := Submodule.span A (Set.range w)
  have hN : N.IsHomogeneous 𝓜 := by
    apply WeightedTorusJets.homogeneous_submodule_span 𝓐 𝓜
    rintro x ⟨i, rfl⟩
    exact ⟨D, hwD i⟩
  have hzero : Module.finrank A (M ⧸ N) = 0 :=
    finrank_quotient_span_eq_zero_of_full_rank hw hr
  have hrank : Module.rank A (M ⧸ N) = 0 := by
    rw [← Module.finrank_eq_rank, hzero, Nat.cast_zero]
  obtain ⟨b, hb0, ⟨E, hbE⟩, hbN⟩ :=
    WeightedTorusJets.exists_homogeneous_annihilator_of_rank_zero 𝓐 𝓜 N hN hrank
  refine ⟨D, E, fun n hn => ⟨?_, ?_⟩⟩
  · have h := finrank_gradedSubmodule_le 𝓜 N n
    change Module.finrank K ↥(𝓜 n ⊓ (Submodule.span A (Set.range w)).restrictScalars K) ≤ _ at h
    rw [WeightedTorusJets.finrank_homogeneous_span 𝓐 𝓜 w hwD hw hn, hr, hdim] at h
    exact h
  · have h := finrank_gradedPiece_le_shifted_submodule 𝓐 𝓜 N hb0 hbE hbN n
    change _ ≤ Module.finrank K
      ↥(𝓜 (E + n) ⊓ (Submodule.span A (Set.range w)).restrictScalars K) at h
    rw [WeightedTorusJets.finrank_homogeneous_span 𝓐 𝓜 w hwD hw (by omega), hr, hdim] at h
    simpa only [Nat.add_comm E n] using h
end WeightedTorusJets.Geometry
end
section
namespace WeightedTorusJets.Geometry
open Filter
theorem leadingCoeff_nonneg_of_eventually_nat_eval_nonneg (P : Polynomial ℚ)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ P.eval (n : ℚ)) : 0 ≤ P.leadingCoeff := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (leadingCoeff_pos_of_eventually_nat_eval_nonneg P hP hpos).le
theorem natDegree_leadingCoeff_eq_of_eventually_nat_eval_sandwich
    (P L U : Polynomial ℚ) (d : ℕ)
    (hL : L.natDegree = d) (hU : U.natDegree = d)
    (hLU : L.leadingCoeff = U.leadingCoeff) (hpos : 0 < L.leadingCoeff)
    (hlo : ∀ᶠ n : ℕ in atTop, L.eval (n : ℚ) ≤ P.eval (n : ℚ))
    (hhi : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) ≤ U.eval (n : ℚ)) :
    P.natDegree = d ∧ P.leadingCoeff = L.leadingCoeff := by
  have hlo' : ∀ᶠ n : ℕ in atTop, 0 ≤ (P - L).eval (n : ℚ) := by
    filter_upwards [hlo] with n hn
    simpa only [eval_sub] using sub_nonneg.mpr hn
  have hhi' : ∀ᶠ n : ℕ in atTop, 0 ≤ (U - P).eval (n : ℚ) := by
    filter_upwards [hhi] with n hn
    simpa only [eval_sub] using sub_nonneg.mpr hn
  have hcPL := leadingCoeff_nonneg_of_eventually_nat_eval_nonneg (P - L) hlo'
  have hcUP := leadingCoeff_nonneg_of_eventually_nat_eval_nonneg (U - P) hhi'
  have hLne : L ≠ 0 := leadingCoeff_ne_zero.mp hpos.ne'
  have hUne : U ≠ 0 := leadingCoeff_ne_zero.mp (hLU ▸ hpos.ne')
  have hdegreeLU : L.degree = U.degree := by
    rw [degree_eq_natDegree hLne, degree_eq_natDegree hUne, hL, hU]
  have hdegLP : L.degree ≤ P.degree := by
    by_contra h
    rw [leadingCoeff_sub_of_degree_lt' (lt_of_not_ge h)] at hcPL
    linarith
  have hdegPU : P.degree ≤ U.degree := by
    by_contra h
    have hUP : U.degree < P.degree := lt_of_not_ge h
    have hLP : L.degree < P.degree := hdegreeLU ▸ hUP
    rw [leadingCoeff_sub_of_degree_lt hLP] at hcPL
    rw [leadingCoeff_sub_of_degree_lt' hUP] at hcUP
    have hPne : P ≠ 0 := ne_zero_of_degree_gt hUP
    exact (leadingCoeff_ne_zero.mpr hPne) (by linarith)
  have hdeg : P.degree = L.degree := le_antisymm (hdegPU.trans_eq hdegreeLU.symm) hdegLP
  have hnat : P.natDegree = d := (natDegree_eq_natDegree hdeg).trans hL
  refine ⟨hnat, ?_⟩
  have coeff_nonneg (Q : Polynomial ℚ) (hQ : Q.natDegree ≤ d)
      (hQpos : ∀ᶠ n : ℕ in atTop, 0 ≤ Q.eval (n : ℚ)) : 0 ≤ Q.coeff d := by
    rcases hQ.eq_or_lt with h | h
    · rw [← h, coeff_natDegree]
      exact leadingCoeff_nonneg_of_eventually_nat_eval_nonneg Q hQpos
    · rw [coeff_eq_zero_of_natDegree_lt h]
  have hsub₁ : (P - L).natDegree ≤ d := by
    simpa only [hnat, hL, max_self] using natDegree_sub_le P L
  have hsub₂ : (U - P).natDegree ≤ d := by
    simpa only [hnat, hU, max_self] using natDegree_sub_le U P
  have hcoeff₁ := coeff_nonneg (P - L) hsub₁ hlo'
  have hcoeff₂ := coeff_nonneg (U - P) hsub₂ hhi'
  have hcoeffP : P.coeff d = P.leadingCoeff := by rw [← hnat, coeff_natDegree]
  have hcoeffL : L.coeff d = L.leadingCoeff := by rw [← hL, coeff_natDegree]
  have hcoeffU : U.coeff d = U.leadingCoeff := by rw [← hU, coeff_natDegree]
  rw [coeff_sub, hcoeffP, hcoeffL] at hcoeff₁
  rw [coeff_sub, hcoeffU, hcoeffP, ← hLU] at hcoeff₂
  linarith
theorem natDegree_leadingCoeff_eq_of_eventually_binomial_sandwich
    (P : Polynomial ℚ) (d D E r : ℕ) (hr : 0 < r)
    (hlo : ∀ᶠ n : ℕ in atTop,
      (r : ℚ) * ((n - D + d).choose d : ℚ) ≤ P.eval (n : ℚ))
    (hhi : ∀ᶠ n : ℕ in atTop,
      P.eval (n : ℚ) ≤ (r : ℚ) * ((n + E - D + d).choose d : ℚ)) :
    P.natDegree = d ∧ P.leadingCoeff = (r : ℚ) / (d.factorial : ℚ) := by
  let L : Polynomial ℚ := (r : ℚ) • preHilbertPoly ℚ d D
  let U : Polynomial ℚ := (r : ℚ) •
    (preHilbertPoly ℚ d D).comp (Polynomial.X + Polynomial.C (E : ℚ))
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hL : L.natDegree = d := by
    dsimp [L]
    rw [natDegree_smul _ hr0, natDegree_preHilbertPoly]
  have hU : U.natDegree = d := by
    dsimp [U]
    rw [natDegree_smul _ hr0, natDegree_comp, natDegree_preHilbertPoly,
      natDegree_add_C, natDegree_X, mul_one]
  have hcL : L.leadingCoeff = (r : ℚ) / (d.factorial : ℚ) := by
    rw [leadingCoeff, hL]
    change ((r : ℚ) • preHilbertPoly ℚ d D).coeff d = _
    rw [Polynomial.coeff_smul, coeff_preHilbertPoly_self]
    rfl
  have hcU : U.leadingCoeff = (r : ℚ) / (d.factorial : ℚ) := by
    have hcompdeg : ((preHilbertPoly ℚ d D).comp (X + C (E : ℚ))).natDegree = d := by
      rw [natDegree_comp, natDegree_preHilbertPoly, natDegree_add_C, natDegree_X, mul_one]
    have hcompcoeff : ((preHilbertPoly ℚ d D).comp (X + C (E : ℚ))).coeff d =
        ((preHilbertPoly ℚ d D).comp (X + C (E : ℚ))).leadingCoeff := by
      calc
        _ = ((preHilbertPoly ℚ d D).comp (X + C (E : ℚ))).coeff
            ((preHilbertPoly ℚ d D).comp (X + C (E : ℚ))).natDegree :=
          congrArg ((preHilbertPoly ℚ d D).comp (X + C (E : ℚ))).coeff hcompdeg.symm
        _ = _ := coeff_natDegree
    rw [leadingCoeff, hU]
    change ((r : ℚ) • (preHilbertPoly ℚ d D).comp (X + C (E : ℚ))).coeff d = _
    rw [Polynomial.coeff_smul, hcompcoeff,
      leadingCoeff_comp (by rw [natDegree_add_C, natDegree_X]; decide),
      leadingCoeff_preHilbertPoly, leadingCoeff_X_add_C, one_pow, mul_one]
    rfl
  have hLpos : 0 < L.leadingCoeff := by rw [hcL]; positivity
  have hL_eval : ∀ᶠ n : ℕ in atTop, L.eval (n : ℚ) ≤ P.eval (n : ℚ) := by
    filter_upwards [hlo, eventually_ge_atTop D] with n hn hDn
    have hind : n + d - D = n - D + d := by omega
    simpa only [L, eval_smul, smul_eq_mul,
      preHilbertPoly_eq_choose_add_sub ℚ d (by omega : D ≤ n + d), hind] using hn
  have hU_eval : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) ≤ U.eval (n : ℚ) := by
    filter_upwards [hhi, eventually_ge_atTop D] with n hn hDn
    have hind : n + E + d - D = n + E - D + d := by omega
    simpa only [U, eval_smul, smul_eq_mul, eval_comp, eval_add, eval_X, eval_C,
      ← Nat.cast_add,
      preHilbertPoly_eq_choose_add_sub ℚ d (by omega : D ≤ n + E + d), hind] using hn
  obtain ⟨hdeg, hlc⟩ := natDegree_leadingCoeff_eq_of_eventually_nat_eval_sandwich
    P L U d hL hU (hcL.trans hcU.symm) hLpos hL_eval hU_eval
  exact ⟨hdeg, hlc.trans hcL⟩
end WeightedTorusJets.Geometry
end
section
namespace WeightedTorusJets.Geometry
open Filter
theorem hilbertPolynomial_degree_coefficient_eq_rank
    {K A M : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [Module.Finite A M] [Module.IsTorsionFree A M] [Nontrivial M]
    (𝓐 : ℕ → Submodule K A) [GradedAlgebra 𝓐]
    (𝓜 : ℕ → Submodule K M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝓐 𝓜] [∀ n, Module.Finite K (𝓜 n)]
    {a : A} (ha0 : a ≠ 0) (ha1 : a ∈ 𝓐 1)
    (d : ℕ) (hdim : ∀ n, Module.finrank K (𝓐 n) = (n + d).choose d)
    (P : Polynomial ℚ)
    (hP : ∀ᶠ n : ℕ in atTop, (Module.finrank K (𝓜 n) : ℚ) = P.eval (n : ℚ)) :
    P.natDegree = d ∧ (d.factorial : ℚ) * P.leadingCoeff = (Module.finrank A M : ℚ) := by
  obtain ⟨D, E, hDE⟩ := exists_hilbert_finrank_sandwich 𝓐 𝓜 ha0 ha1 d hdim
  have hlo : ∀ᶠ n : ℕ in atTop,
      (Module.finrank A M : ℚ) * ((n - D + d).choose d : ℚ) ≤ P.eval (n : ℚ) := by
    filter_upwards [hP, eventually_ge_atTop D] with n hPn hn
    rw [← hPn]
    exact_mod_cast (hDE n hn).1
  have hhi : ∀ᶠ n : ℕ in atTop,
      P.eval (n : ℚ) ≤ (Module.finrank A M : ℚ) * ((n + E - D + d).choose d : ℚ) := by
    filter_upwards [hP, eventually_ge_atTop D] with n hPn hn
    rw [← hPn]
    exact_mod_cast (hDE n hn).2
  obtain ⟨hdeg, hlc⟩ := natDegree_leadingCoeff_eq_of_eventually_binomial_sandwich
    P d D E (Module.finrank A M) (Module.finrank_pos (R := A) (M := M)) hlo hhi
  refine ⟨hdeg, ?_⟩
  rw [hlc]
  field_simp
end WeightedTorusJets.Geometry
end
section
open scoped BigOperators DirectSum
namespace WeightedTorusJets.Geometry
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (𝓜 : ℕ → Submodule K M) [DirectSum.Decomposition 𝓜]
    (N : Submodule K M)
end WeightedTorusJets.Geometry
end
end
end
end Erdos970
end OAI
end

-- OAI.NumberTheory.Jacobsthal.Siegel.GradedIdealQuotient
noncomputable section
namespace OAI
namespace Erdos970
section
section
section
open scoped BigOperators DirectSum
namespace WeightedTorusJets.Geometry
end WeightedTorusJets.Geometry
end
section
namespace WeightedTorusJets.Geometry
end WeightedTorusJets.Geometry
end
section
namespace WeightedTorusJets.Geometry
open MvPolynomial
theorem linear_quotient_map_homogeneous_mem
    {K σ τ : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (g : MvPolynomial τ K →ₐ[K] (MvPolynomial σ K ⧸ I))
    (hlin : ∀ i, ∃ l : MvPolynomial σ K,
      l.IsHomogeneous 1 ∧ g (X i) = Ideal.Quotient.mk I l)
    {d : ℕ} {p : MvPolynomial τ K} (hp : p.IsHomogeneous d) :
    g p ∈ (homogeneousSubmodule σ K d).map (Ideal.Quotient.mkₐ K I).toLinearMap := by
  classical
  choose l hl hgl using hlin
  have hg : g = (Ideal.Quotient.mkₐ K I).comp (MvPolynomial.aeval l) := by
    ext i
    simpa only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk] using hgl i
  refine ⟨MvPolynomial.aeval l p, ?_, ?_⟩
  · change (MvPolynomial.aeval l p).IsHomogeneous d
    simpa only [one_mul] using hp.aeval l hl
  · rw [hg]
    rfl
theorem linear_quotient_map_gradedSMul
    {K σ τ : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (g : MvPolynomial τ K →ₐ[K] (MvPolynomial σ K ⧸ I))
    (hlin : ∀ i, ∃ l : MvPolynomial σ K,
      l.IsHomogeneous 1 ∧ g (X i) = Ideal.Quotient.mk I l) :
    let _ := g.toRingHom.toAlgebra
    let _ : Module (MvPolynomial τ K) (MvPolynomial σ K ⧸ I) :=
      g.toRingHom.toAlgebra.toModule
    let _ : SMul (MvPolynomial τ K) (MvPolynomial σ K ⧸ I) :=
      g.toRingHom.toAlgebra.toSMul
    SetLike.GradedSMul (homogeneousSubmodule τ K)
      (fun n => (homogeneousSubmodule σ K n).map
        (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  let _ := g.toRingHom.toAlgebra
  let _ : Module (MvPolynomial τ K) (MvPolynomial σ K ⧸ I) :=
    g.toRingHom.toAlgebra.toModule
  let _ : SMul (MvPolynomial τ K) (MvPolynomial σ K ⧸ I) :=
    g.toRingHom.toAlgebra.toSMul
  constructor
  intro i j p y hp hy
  obtain ⟨a, ha, hga⟩ := linear_quotient_map_homogeneous_mem I g hlin hp
  obtain ⟨b, hb, hgb⟩ := hy
  refine ⟨a * b, ?_, ?_⟩
  · exact SetLike.GradedMul.mul_mem ha hb
  · change Ideal.Quotient.mk I (a * b) = g p * y
    rw [map_mul]
    exact congrArg₂ (· * ·) hga hgb
end WeightedTorusJets.Geometry
end
section
namespace WeightedTorusJets
end WeightedTorusJets
end
section
namespace WeightedTorusJets.Geometry.GradedQuotient
open MvPolynomial Filter
local instance ddLocal421x116z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
end WeightedTorusJets.Geometry.GradedQuotient
end
end
end
end Erdos970
end OAI
end

-- DistinctDistances.TrackB.SegreCoefficients
noncomputable section
namespace DistinctDistances.TrackB
open scoped BigOperators
def segreCoeff (p u : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (u + 1), (p.choose k : ℤ) * (-2 : ℤ) ^ (u - k)
private theorem coeff_one_add_X_pow (p u : ℕ) :
    PowerSeries.coeff u ((1 + PowerSeries.X : PowerSeries ℤ) ^ p) = (p.choose u : ℤ) := by
  have hpow : (1 + PowerSeries.X : PowerSeries ℤ) ^ p =
      ((((1 : Polynomial ℤ) + Polynomial.X) ^ p : Polynomial ℤ) : PowerSeries ℤ) := by
    simp
  rw [hpow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
private theorem segreCoeff_add_twice (p u : ℕ) :
    segreCoeff p (u + 1) + 2 * segreCoeff p u = (p.choose (u + 1) : ℤ) := by
  unfold segreCoeff
  rw [Finset.sum_range_succ]
  have hs :
      (∑ k ∈ Finset.range (u + 1), (p.choose k : ℤ) * (-2 : ℤ) ^ (u + 1 - k)) =
        (-2 : ℤ) * ∑ k ∈ Finset.range (u + 1), (p.choose k : ℤ) * (-2 : ℤ) ^ (u - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have he : u + 1 - k = (u - k) + 1 := by omega
    rw [he, pow_succ]
    ring
  rw [hs]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring
theorem segreCoeff_zero (p : ℕ) : segreCoeff p 0 = 1 := by
  unfold segreCoeff
  simp
theorem segreCoeff_one (p : ℕ) : segreCoeff p 1 = (p : ℤ) - 2 := by
  unfold segreCoeff
  simp [Finset.sum_range_succ]
  ring
private theorem segreCoeff_succ_left (p : ℕ) :
    ∀ u : ℕ, 0 < u →
      segreCoeff (p + 1) u = segreCoeff p u + segreCoeff p (u - 1) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    cases u with
    | zero => omega
    | succ u =>
      cases u with
      | zero =>
        rw [segreCoeff_one, segreCoeff_one, segreCoeff_zero]
        push_cast
        ring
      | succ u =>
        have hi :
            segreCoeff (p + 1) (u + 1) =
              segreCoeff p (u + 1) + segreCoeff p u := by
          simpa using ih (u + 1) (by omega) (by omega)
        have htop := segreCoeff_add_twice (p + 1) (u + 1)
        have hchoose := Nat.choose_succ_left p (u + 2) (by omega)
        have hmid := segreCoeff_add_twice p (u + 1)
        have hlow := segreCoeff_add_twice p u
        simp only [show u + 1 + 1 = u + 2 from by omega,
          show u + 2 - 1 = u + 1 from by omega] at htop hchoose hmid
        have hchooseZ : ((p + 1).choose (u + 2) : ℤ) =
            (p.choose (u + 1) : ℤ) + (p.choose (u + 2) : ℤ) := by
          exact_mod_cast hchoose
        simp only [show u + 1 + 1 = u + 2 from by omega,
          show u + 2 - 1 = u + 1 from by omega] at ⊢
        nlinarith [hchooseZ]
theorem segreCoeff_two_step (p u : ℕ) (hp : 2 ≤ p) (hu : 2 ≤ u) :
    segreCoeff p u = ((p - 2).choose u : ℤ) + segreCoeff (p - 2) (u - 2) := by
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  obtain ⟨u', hu'⟩ : ∃ u', u = u' + 2 := ⟨u - 2, by omega⟩
  rw [hp', hu']
  have h1 := segreCoeff_succ_left (p' + 1) (u' + 2) (by omega)
  have h2 := segreCoeff_succ_left p' (u' + 2) (by omega)
  have h3 := segreCoeff_succ_left p' (u' + 1) (by omega)
  have h4 := segreCoeff_add_twice p' (u' + 1)
  have h1' :
      segreCoeff (p' + 2) (u' + 2) =
        segreCoeff (p' + 1) (u' + 2) + segreCoeff (p' + 1) (u' + 1) := by
    simpa [Nat.add_assoc] using h1
  have h2' :
      segreCoeff (p' + 1) (u' + 2) =
        segreCoeff p' (u' + 2) + segreCoeff p' (u' + 1) := by
    simpa [Nat.add_assoc] using h2
  have h3' :
      segreCoeff (p' + 1) (u' + 1) =
        segreCoeff p' (u' + 1) + segreCoeff p' u' := by
    simpa [Nat.add_assoc] using h3
  simp only [Nat.add_sub_cancel] at h4 ⊢
  rw [h1', h2', h3']
  nlinarith
theorem segreCoeff_nonnegative (p u : ℕ) (hpu : u + 1 ≤ p) :
    0 ≤ segreCoeff p u := by
  have hmain : ∀ p u, u + 1 ≤ p → 0 ≤ segreCoeff p u := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro u hpu
      cases u with
      | zero =>
        rw [segreCoeff_zero]
        norm_num
      | succ u =>
        by_cases hu : u = 0
        · subst u
          rw [segreCoeff_one]
          exact sub_nonneg.mpr (by exact_mod_cast hpu)
        · have hu' : 2 ≤ u + 1 := by omega
          have hp' : 2 ≤ p := by omega
          have hrec := segreCoeff_two_step p (u + 1) hp' hu'
          rw [hrec]
          apply add_nonneg
          · exact Int.natCast_nonneg _
          · apply ih (p - 2) (by omega) (u - 1)
            omega
  exact hmain p u hpu
section FormalSeries
variable {R : Type*} [CommRing R]
end FormalSeries
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.IncidenceMoments
noncomputable section
namespace DistinctDistances.TrackB.IncidenceMoments
open scoped BigOperators
theorem alternating_choose_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ)) =
      if n = 0 then 1 else 0 := by
  exact_mod_cast (Int.alternating_sum_range_choose (n := n))
theorem alternating_choose_moment (e a : ℕ) (ha : a ≤ e) :
    (∑ k ∈ Finset.range (e + 1),
      (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k.choose a : ℚ)) =
      if a = e then (-1 : ℚ) ^ e else 0 := by
  have heq : e + 1 = a + (e - a + 1) := by omega
  have hlow : (∑ k ∈ Finset.range a,
      (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k.choose a : ℚ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  have hchoose : ∀ r : ℕ,
      (e.choose (a + r) : ℚ) * ((a + r).choose a : ℚ) =
        (e.choose a : ℚ) * ((e - a).choose r : ℚ) := by
    intro r
    have hNat : e.choose (a + r) * (a + r).choose a =
        e.choose a * (e - a).choose r := by
      simpa using (Nat.choose_mul (n := e) (k := a + r) (s := a) (by omega))
    exact_mod_cast hNat
  calc
    (∑ k ∈ Finset.range (e + 1),
        (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k.choose a : ℚ)) =
        (∑ k ∈ Finset.range a,
          (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k.choose a : ℚ)) +
        ∑ r ∈ Finset.range (e - a + 1),
          (-1 : ℚ) ^ (a + r) * (e.choose (a + r) : ℚ) * ((a + r).choose a : ℚ) := by
      rw [heq, Finset.sum_range_add]
    _ = (-1 : ℚ) ^ a * (e.choose a : ℚ) *
        ∑ r ∈ Finset.range (e - a + 1), (-1 : ℚ) ^ r * ((e - a).choose r : ℚ) := by
      rw [hlow, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_add]
      calc
        ((-1 : ℚ) ^ a * (-1 : ℚ) ^ r) * (e.choose (a + r) : ℚ) *
            ((a + r).choose a : ℚ) =
            (-1 : ℚ) ^ a * (-1 : ℚ) ^ r *
              ((e.choose (a + r) : ℚ) * ((a + r).choose a : ℚ)) := by ring
        _ = (-1 : ℚ) ^ a * (-1 : ℚ) ^ r *
            ((e.choose a : ℚ) * ((e - a).choose r : ℚ)) := by rw [hchoose]
        _ = _ := by ring
    _ = if a = e then (-1 : ℚ) ^ e else 0 := by
      rw [alternating_choose_sum]
      by_cases h : a = e
      · subst a
        simp
      · have hn : e - a ≠ 0 := by omega
        simp [h, hn]
theorem alternating_descFactorial_moment (e a : ℕ) (ha : a ≤ e) :
    (∑ k ∈ Finset.range (e + 1),
      (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k.descFactorial a : ℚ)) =
      if a = e then (-1 : ℚ) ^ e * (e.factorial : ℚ) else 0 := by
  have heq : (∑ k ∈ Finset.range (e + 1),
      (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k.descFactorial a : ℚ)) =
      (a.factorial : ℚ) * ∑ k ∈ Finset.range (e + 1),
        (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k.choose a : ℚ) := by
    simp_rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [heq, alternating_choose_moment e a ha]
  by_cases h : a = e
  · simp [h, mul_comm]
  · simp [h]
theorem alternating_power_expansion (e a : ℕ) :
    (∑ k ∈ Finset.range (e + 1),
      (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k : ℚ) ^ a) =
      ∑ r ∈ Finset.range (a + 1), (Nat.stirlingSecond a r : ℚ) *
        ∑ k ∈ Finset.range (e + 1),
          (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k.descFactorial r : ℚ) := by
  have hexp : ∀ k : ℕ, (k : ℚ) ^ a =
      ∑ r ∈ Finset.range (a + 1), (Nat.stirlingSecond a r : ℚ) * (k.descFactorial r : ℚ) := by
    intro k
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k a
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intros
  apply Finset.sum_congr rfl
  intros
  ring
theorem alternating_power_moment_zero (e a : ℕ) (ha : a < e) :
    (∑ k ∈ Finset.range (e + 1),
      (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k : ℚ) ^ a) = 0 := by
  rw [alternating_power_expansion]
  apply Finset.sum_eq_zero
  intro r hr
  have hre : r < e := by have := Finset.mem_range.mp hr; omega
  rw [alternating_descFactorial_moment e r hre.le]
  simp [ne_of_lt hre]
theorem alternating_polynomial_moment_zero (e : ℕ) (F : Polynomial ℚ)
    (hF : F.natDegree < e) :
    (∑ k ∈ Finset.range (e + 1), (-1 : ℚ) ^ k * (e.choose k : ℚ) * F.eval (k : ℚ)) = 0 := by
  have heval : ∀ k : ℕ, F.eval (k : ℚ) =
      ∑ a ∈ F.support, F.coeff a * (k : ℚ) ^ a := by
    intro k
    exact Polynomial.eval_eq_sum
  rw [show (∑ k ∈ Finset.range (e + 1),
      (-1 : ℚ) ^ k * (e.choose k : ℚ) * F.eval (k : ℚ)) =
      ∑ a ∈ F.support, F.coeff a * ∑ k ∈ Finset.range (e + 1),
        (-1 : ℚ) ^ k * (e.choose k : ℚ) * (k : ℚ) ^ a by
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intros
    apply Finset.sum_congr rfl
    intros
    ring]
  apply Finset.sum_eq_zero
  intro a ha
  have hae : a < e := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp a ha) hF
  rw [alternating_power_moment_zero e a hae, mul_zero]
noncomputable def polynomialMoment (b : ℕ) : Polynomial ℚ →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun m => DistribSMul.toLinearMap ℚ ℚ ((-(m : ℚ)) ^ b)
theorem polynomialMoment_apply (b : ℕ) (F : Polynomial ℚ) :
    polynomialMoment b F = ∑ m ∈ F.support, F.coeff m * (-(m : ℚ)) ^ b := by
  simp [polynomialMoment, Polynomial.lsum, Polynomial.sum_def, smul_eq_mul, mul_comm]
theorem taylor_one_coeff_choose (r : ℕ) (F : Polynomial ℚ) :
    (Polynomial.taylor 1 F).coeff r =
      ∑ m ∈ F.support, (m.choose r : ℚ) * F.coeff m := by
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply, Polynomial.sum_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one]
theorem descFactorial_coeff_taylor (r : ℕ) (F : Polynomial ℚ) :
    (∑ m ∈ F.support, F.coeff m * (m.descFactorial r : ℚ)) =
      (r.factorial : ℚ) * (Polynomial.taylor 1 F).coeff r := by
  rw [taylor_one_coeff_choose, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring
theorem polynomialMoment_taylor (b : ℕ) (F : Polynomial ℚ) :
    polynomialMoment b F = (-1 : ℚ) ^ b *
      ∑ r ∈ Finset.range (b + 1),
        (Nat.stirlingSecond b r : ℚ) * (r.factorial : ℚ) *
          (Polynomial.taylor 1 F).coeff r := by
  have hexp : ∀ m : ℕ, (-(m : ℚ)) ^ b = (-1 : ℚ) ^ b *
      ∑ r ∈ Finset.range (b + 1),
        (Nat.stirlingSecond b r : ℚ) * (m.descFactorial r : ℚ) := by
    intro m
    rw [neg_pow]
    congr 1
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m b
  rw [polynomialMoment_apply]
  calc
    (∑ m ∈ F.support, F.coeff m * (-(m : ℚ)) ^ b) =
        (-1 : ℚ) ^ b * ∑ r ∈ Finset.range (b + 1), (Nat.stirlingSecond b r : ℚ) *
          ∑ m ∈ F.support, F.coeff m * (m.descFactorial r : ℚ) := by
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intros
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [descFactorial_coeff_taylor]
      ring
theorem taylor_root_factor (d : ℕ) (Q : Polynomial ℚ) :
    Polynomial.taylor 1 ((1 - Polynomial.X) ^ d * Q) =
      Polynomial.C ((-1 : ℚ) ^ d) *
        (Polynomial.X ^ d * Polynomial.taylor 1 Q) := by
  have hlin : Polynomial.taylor (1 : ℚ) (1 - Polynomial.X) = -Polynomial.X := by
    simp [Polynomial.taylor_apply]
  have hpow : (-Polynomial.X : Polynomial ℚ) ^ d =
      Polynomial.C ((-1 : ℚ) ^ d) * Polynomial.X ^ d := by
    rw [neg_pow]
    congr 1
    simpa using (map_pow (Polynomial.C : ℚ →+* Polynomial ℚ) (-1 : ℚ) d).symm
  rw [Polynomial.taylor_mul, Polynomial.taylor_pow, hlin, hpow, mul_assoc]
theorem taylor_root_coeff_lt (d r : ℕ) (hr : r < d) (Q : Polynomial ℚ) :
    (Polynomial.taylor 1 ((1 - Polynomial.X) ^ d * Q)).coeff r = 0 := by
  rw [taylor_root_factor, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp [not_le_of_gt hr]
theorem taylor_root_coeff_self (d : ℕ) (Q : Polynomial ℚ) :
    (Polynomial.taylor 1 ((1 - Polynomial.X) ^ d * Q)).coeff d =
      (-1 : ℚ) ^ d * Q.eval 1 := by
  rw [taylor_root_factor, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp
theorem polynomialMoment_root_zero (d b : ℕ) (hb : b < d) (Q : Polynomial ℚ) :
    polynomialMoment b ((1 - Polynomial.X) ^ d * Q) = 0 := by
  rw [polynomialMoment_taylor]
  have hzero : (∑ r ∈ Finset.range (b + 1),
      (Nat.stirlingSecond b r : ℚ) * (r.factorial : ℚ) *
        (Polynomial.taylor 1 ((1 - Polynomial.X) ^ d * Q)).coeff r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hrd : r < d := by have := Finset.mem_range.mp hr; omega
    rw [taylor_root_coeff_lt d r hrd Q, mul_zero]
  rw [hzero, mul_zero]
theorem polynomialMoment_root_top (d : ℕ) (Q : Polynomial ℚ) :
    polynomialMoment d ((1 - Polynomial.X) ^ d * Q) =
      (d.factorial : ℚ) * Q.eval 1 := by
  rw [polynomialMoment_taylor, Finset.sum_range_succ]
  have hzero : (∑ r ∈ Finset.range d,
      (Nat.stirlingSecond d r : ℚ) * (r.factorial : ℚ) *
        (Polynomial.taylor 1 ((1 - Polynomial.X) ^ d * Q)).coeff r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [taylor_root_coeff_lt d r (Finset.mem_range.mp hr) Q, mul_zero]
  rw [hzero, zero_add, taylor_root_coeff_self]
  simp only [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
  have hsign : (-1 : ℚ) ^ d * (-1 : ℚ) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℚ) ^ d * ((d.factorial : ℚ) * ((-1 : ℚ) ^ d * Q.eval 1)) =
        ((-1 : ℚ) ^ d * (-1 : ℚ) ^ d) * ((d.factorial : ℚ) * Q.eval 1) := by ring
    _ = _ := by rw [hsign, one_mul]
noncomputable def powerMomentSeries (a : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (m : ℚ) ^ a
theorem shifted_geometric_choose (r m : ℕ) :
    PowerSeries.coeff m
      (PowerSeries.X ^ r * (PowerSeries.invOneSubPow ℚ (r + 1) : PowerSeries ℚ)) =
        (m.choose r : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hr
  · simp only [PowerSeries.invOneSubPow, PowerSeries.coeff_mk]
    rw [Nat.add_sub_of_le hr]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)]
theorem powerMomentSeries_stirling (a : ℕ) :
    powerMomentSeries a = ∑ r ∈ Finset.range (a + 1),
      PowerSeries.C ((Nat.stirlingSecond a r : ℚ) * (r.factorial : ℚ)) *
        (PowerSeries.X ^ r * (PowerSeries.invOneSubPow ℚ (r + 1) : PowerSeries ℚ)) := by
  ext m
  simp only [powerMomentSeries, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul,
    shifted_geometric_choose]
  calc
    (m : ℚ) ^ a = ∑ r ∈ Finset.range (a + 1),
        (Nat.stirlingSecond a r : ℚ) * (m.descFactorial r : ℚ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m a
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring
theorem one_sub_pow_mul_invOneSubPow (e d : ℕ) (hd : d ≤ e) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ e * PowerSeries.invOneSubPow ℚ d =
      (1 - PowerSeries.X : PowerSeries ℚ) ^ (e - d) := by
  have hunit : (1 - PowerSeries.X : PowerSeries ℚ) ^ d *
      PowerSeries.invOneSubPow ℚ d = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℚ d).inv_val
  have heq : e = (e - d) + d := by omega
  rw [heq, pow_add, mul_assoc, hunit, mul_one]
  congr 1
  omega
noncomputable def triangleMomentPolynomial (e a t : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (t + 1),
    Polynomial.C ((Nat.stirlingSecond a r : ℚ) * (Nat.stirlingSecond t s : ℚ) *
      (r.factorial : ℚ) * (s.factorial : ℚ)) *
        (Polynomial.X ^ (r + s) * (1 - Polynomial.X) ^ (e - r - s - 2))
theorem triangleMomentPolynomial_series (e a t : ℕ) (hbound : a + t + 2 ≤ e) :
    (triangleMomentPolynomial e a t : PowerSeries ℚ) =
      (1 - PowerSeries.X) ^ e * powerMomentSeries a * powerMomentSeries t := by
  change Polynomial.coeToPowerSeries.ringHom (triangleMomentPolynomial e a t) = _
  rw [powerMomentSeries_stirling, powerMomentSeries_stirling]
  simp only [triangleMomentPolynomial, map_sum, map_mul, map_pow, map_sub, map_one]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  conv_rhs =>
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  have hd : (r + 1) + (s + 1) ≤ e := by
    have := Finset.mem_range.mp hr
    have := Finset.mem_range.mp hs
    omega
  have hinv : (PowerSeries.invOneSubPow ℚ (r + 1) : PowerSeries ℚ) *
      PowerSeries.invOneSubPow ℚ (s + 1) =
        PowerSeries.invOneSubPow ℚ ((r + 1) + (s + 1)) := by
    exact_mod_cast (PowerSeries.invOneSubPow_add (S := ℚ) (d := r + 1) (s + 1)).symm
  have hexp : e - r - s - 2 = e - ((r + 1) + (s + 1)) := by omega
  rw [hexp]
  simp only [← map_mul]
  calc
    PowerSeries.C ((Nat.stirlingSecond a r : ℚ) * (Nat.stirlingSecond t s : ℚ) *
        (r.factorial : ℚ) * (s.factorial : ℚ)) *
        (PowerSeries.X ^ (r + s) * (1 - PowerSeries.X) ^ (e - ((r + 1) + (s + 1)))) =
        PowerSeries.C ((Nat.stirlingSecond a r : ℚ) * (Nat.stirlingSecond t s : ℚ) *
          (r.factorial : ℚ) * (s.factorial : ℚ)) * PowerSeries.X ^ (r + s) *
          ((1 - PowerSeries.X : PowerSeries ℚ) ^ e *
            (PowerSeries.invOneSubPow ℚ ((r + 1) + (s + 1)) : PowerSeries ℚ)) := by
      rw [one_sub_pow_mul_invOneSubPow e ((r + 1) + (s + 1)) hd]
      ring
    _ = _ := by
      rw [← hinv, pow_add]
      simp only [map_mul]
      ring
theorem one_sub_X_pow_coeff (e m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℚ) ^ e) =
      (-1 : ℚ) ^ m * (e.choose m : ℚ) := by
  have hc : PowerSeries.coeff m ((1 + PowerSeries.X : PowerSeries ℚ) ^ e) =
      (e.choose m : ℚ) := by
    simpa only [← Polynomial.coe_pow, ← Polynomial.coe_one, ← Polynomial.coe_X,
      ← Polynomial.coe_add, Polynomial.coeff_coe] using Polynomial.coeff_one_add_X_pow ℚ e m
  have hrescale : PowerSeries.rescale (-1 : ℚ) ((1 + PowerSeries.X : PowerSeries ℚ) ^ e) =
      (1 - PowerSeries.X : PowerSeries ℚ) ^ e := by
    simp [map_pow, map_add, sub_eq_add_neg]
  rw [← hrescale, PowerSeries.coeff_rescale, hc]
theorem triangle_series_coefficient (e a t m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℚ) ^ e *
      powerMomentSeries a * powerMomentSeries t) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - k + 1),
        (-1 : ℚ) ^ k * (e.choose k : ℚ) * (l : ℚ) ^ a * ((m - k - l : ℕ) : ℚ) ^ t := by
  rw [mul_assoc, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    powerMomentSeries, PowerSeries.coeff_mk, one_sub_X_pow_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intros
  ring
theorem polynomialMoment_range (b N : ℕ) (F : Polynomial ℚ) (hF : F.natDegree < N) :
    polynomialMoment b F = ∑ m ∈ Finset.range N, F.coeff m * (-(m : ℚ)) ^ b := by
  rw [polynomialMoment_apply]
  have hsub : F.support ⊆ Finset.range N := by
    intro m hm
    exact Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp m hm).trans_lt hF)
  apply Finset.sum_subset hsub
  intro m _ hnot
  have hc : F.coeff m = 0 := by
    simpa only [Polynomial.mem_support_iff, not_not] using hnot
  rw [hc, zero_mul]
theorem polynomialMoment_C_mul (b : ℕ) (c : ℚ) (F : Polynomial ℚ) :
    polynomialMoment b (Polynomial.C c * F) = c * polynomialMoment b F := by
  rw [Polynomial.C_mul', map_smul, smul_eq_mul]
theorem triangle_term_moment_zero (e a t b r s : ℕ)
    (hr : r ≤ a) (hs : s ≤ t) (hbound : a + t + b + 2 < e) :
    polynomialMoment b
      (Polynomial.C ((Nat.stirlingSecond a r : ℚ) * (Nat.stirlingSecond t s : ℚ) *
        (r.factorial : ℚ) * (s.factorial : ℚ)) *
          (Polynomial.X ^ (r + s) * (1 - Polynomial.X) ^ (e - r - s - 2))) = 0 := by
  have hd : b < e - r - s - 2 := by omega
  rw [polynomialMoment_C_mul, mul_comm (Polynomial.X ^ (r + s))]
  rw [polynomialMoment_root_zero (e - r - s - 2) b hd, mul_zero]
theorem triangleMomentPolynomial_moment_zero (e a t b : ℕ)
    (hbound : a + t + b + 2 < e) :
    polynomialMoment b (triangleMomentPolynomial e a t) = 0 := by
  simp only [triangleMomentPolynomial, map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  apply Finset.sum_eq_zero
  intro s hs
  exact triangle_term_moment_zero e a t b r s
    (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) hbound
theorem triangleMomentPolynomial_moment_top (e a t b : ℕ)
    (hbound : a + t + b + 2 = e) :
    polynomialMoment b (triangleMomentPolynomial e a t) =
      (a.factorial : ℚ) * (t.factorial : ℚ) * (b.factorial : ℚ) := by
  simp only [triangleMomentPolynomial, map_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single t]
    · have hd : e - a - t - 2 = b := by omega
      rw [polynomialMoment_C_mul, hd, mul_comm (Polynomial.X ^ (a + t)),
        polynomialMoment_root_top]
      simp [Nat.stirlingSecond_self]
    · intro s hs hne
      have hs' : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      have hd : b < e - a - s - 2 := by omega
      rw [polynomialMoment_C_mul, mul_comm (Polynomial.X ^ (a + s)),
        polynomialMoment_root_zero (e - a - s - 2) b hd, mul_zero]
    · simp
  · intro r hr hne
    apply Finset.sum_eq_zero
    intro s hs
    have hr' : r ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hs' : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hd : b < e - r - s - 2 := by omega
    rw [polynomialMoment_C_mul, mul_comm (Polynomial.X ^ (r + s)),
      polynomialMoment_root_zero (e - r - s - 2) b hd, mul_zero]
  · simp
theorem triangleMomentPolynomial_degree (e a t : ℕ) (hbound : a + t + 2 ≤ e) :
    (triangleMomentPolynomial e a t).natDegree ≤ e - 2 := by
  unfold triangleMomentPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r hr
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply Polynomial.natDegree_mul_le.trans
  have hsub : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℚ) Polynomial.X
  have hpow := Polynomial.natDegree_pow_le_of_le (e - r - s - 2) hsub
  simp only [Polynomial.natDegree_X_pow, mul_one] at hpow ⊢
  have := Finset.mem_range.mp hr
  have := Finset.mem_range.mp hs
  omega
noncomputable def triangleMoment (e a t b : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (e - 1), ∑ k ∈ Finset.range (m + 1),
    ∑ l ∈ Finset.range (m - k + 1),
      (-1 : ℚ) ^ k * (e.choose k : ℚ) * (l : ℚ) ^ a *
        ((m - k - l : ℕ) : ℚ) ^ t * (-(m : ℚ)) ^ b
theorem triangleMoment_eq_polynomialMoment (e a t b : ℕ) (hbound : a + t + 2 ≤ e) :
    triangleMoment e a t b = polynomialMoment b (triangleMomentPolynomial e a t) := by
  have hdegree : (triangleMomentPolynomial e a t).natDegree < e - 1 := by
    have hd := triangleMomentPolynomial_degree e a t hbound
    omega
  rw [polynomialMoment_range b (e - 1) (triangleMomentPolynomial e a t) hdegree]
  unfold triangleMoment
  apply Finset.sum_congr rfl
  intro m _
  rw [← Polynomial.coeff_coe, triangleMomentPolynomial_series e a t hbound,
    triangle_series_coefficient]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
theorem triangleMoment_zero (e a t b : ℕ) (hbound : a + t + b + 2 < e) :
    triangleMoment e a t b = 0 := by
  rw [triangleMoment_eq_polynomialMoment e a t b (by omega)]
  exact triangleMomentPolynomial_moment_zero e a t b hbound
theorem triangleMoment_top (e a t b : ℕ) (hbound : a + t + b + 2 = e) :
    triangleMoment e a t b =
      (a.factorial : ℚ) * (t.factorial : ℚ) * (b.factorial : ℚ) := by
  rw [triangleMoment_eq_polynomialMoment e a t b (by omega)]
  exact triangleMomentPolynomial_moment_top e a t b hbound
theorem triangleMomentPolynomial_coefficient (e a t m : ℕ) (hbound : a + t + 2 ≤ e) :
    (triangleMomentPolynomial e a t).coeff m =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - k + 1),
        (-1 : ℚ) ^ k * (e.choose k : ℚ) * (l : ℚ) ^ a * ((m - k - l : ℕ) : ℚ) ^ t := by
  rw [← Polynomial.coeff_coe, triangleMomentPolynomial_series e a t hbound]
  exact triangle_series_coefficient e a t m
theorem shifted_power_expansion (p m l : ℕ) :
    (-(m : ℚ) - (l : ℚ)) ^ p =
      ∑ a ∈ Finset.range (p + 1), (p.choose a : ℚ) * (-1 : ℚ) ^ a *
        (-(m : ℚ)) ^ (p - a) * (l : ℚ) ^ a := by
  rw [show -(m : ℚ) - (l : ℚ) = -(l : ℚ) + -(m : ℚ) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro a _
  rw [neg_pow]
  ring
noncomputable def shiftedSliceMoment (e p t m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - k + 1),
    (-1 : ℚ) ^ k * (e.choose k : ℚ) * (-(m : ℚ) - (l : ℚ)) ^ p *
      ((m - k - l : ℕ) : ℚ) ^ t
theorem shiftedSliceMoment_expansion (e p t m : ℕ) (hbound : p + t + 2 ≤ e) :
    shiftedSliceMoment e p t m = ∑ a ∈ Finset.range (p + 1),
      (p.choose a : ℚ) * (-1 : ℚ) ^ a * (-(m : ℚ)) ^ (p - a) *
        (triangleMomentPolynomial e a t).coeff m := by
  calc
    shiftedSliceMoment e p t m =
        ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - k + 1),
          ∑ a ∈ Finset.range (p + 1),
            ((p.choose a : ℚ) * (-1 : ℚ) ^ a * (-(m : ℚ)) ^ (p - a)) *
              ((-1 : ℚ) ^ k * (e.choose k : ℚ) * (l : ℚ) ^ a *
                ((m - k - l : ℕ) : ℚ) ^ t) := by
      unfold shiftedSliceMoment
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [shifted_power_expansion, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (p + 1),
          ∑ l ∈ Finset.range (m - k + 1),
            ((p.choose a : ℚ) * (-1 : ℚ) ^ a * (-(m : ℚ)) ^ (p - a)) *
              ((-1 : ℚ) ^ k * (e.choose k : ℚ) * (l : ℚ) ^ a *
                ((m - k - l : ℕ) : ℚ) ^ t) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      have hab : a + t + 2 ≤ e := by have := Finset.mem_range.mp ha; omega
      rw [triangleMomentPolynomial_coefficient e a t m hab, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
theorem shiftedSliceMoment_boundary_zero (e p t m : ℕ) (hbound : p + t + 2 ≤ e)
    (hm : e - 1 ≤ m) : shiftedSliceMoment e p t m = 0 := by
  rw [shiftedSliceMoment_expansion e p t m hbound]
  apply Finset.sum_eq_zero
  intro a ha
  have hab : a + t + 2 ≤ e := by have := Finset.mem_range.mp ha; omega
  have hd : (triangleMomentPolynomial e a t).natDegree < m := by
    have hd := triangleMomentPolynomial_degree e a t hab
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero]
theorem segreCoeff_succ (P n : ℕ) :
    segreCoeff P (n + 1) = (P.choose (n + 1) : ℤ) - 2 * segreCoeff P n := by
  unfold segreCoeff
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (P.choose k : ℤ) * (-2 : ℤ) ^ (n + 1 - k)) =
      -2 * ∑ k ∈ Finset.range (n + 1), (P.choose k : ℤ) * (-2 : ℤ) ^ (n - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have heq : n + 1 - k = (n - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [heq, pow_succ]
    ring
  rw [hsum]
  ring
def alternatingSegreCoeff (P u : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (u + 1), (-1 : ℤ) ^ a * ((P - 1 - a).choose (u - a) : ℤ)
theorem alternatingSegreCoeff_succ (P n : ℕ) (hP : n + 2 ≤ P) :
    alternatingSegreCoeff P (n + 1) =
      (P.choose (n + 1) : ℤ) - 2 * alternatingSegreCoeff P n := by
  let G : ℤ := ∑ a ∈ Finset.range (n + 2),
    (-1 : ℤ) ^ a * ((P - a).choose (n + 1 - a) : ℤ)
  have hpascal : ∀ a ≤ n,
      ((P - 1 - a).choose (n + 1 - a) : ℤ) +
        ((P - 1 - a).choose (n - a) : ℤ) = ((P - a).choose (n + 1 - a) : ℤ) := by
    intro a ha
    have hPa : P - a = (P - 1 - a) + 1 := by omega
    have hna : n + 1 - a = (n - a) + 1 := by omega
    rw [hPa, hna, Nat.choose_succ_succ, Nat.cast_add]
    ring
  have hFG : alternatingSegreCoeff P (n + 1) + alternatingSegreCoeff P n = G := by
    unfold alternatingSegreCoeff G
    rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [show (∑ a ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ a * ((P - 1 - a).choose (n + 1 - a) : ℤ)) + (-1 : ℤ) ^ (n + 1) +
        (∑ a ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ a * ((P - 1 - a).choose (n - a) : ℤ)) =
        (∑ a ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ a * (((P - 1 - a).choose (n + 1 - a) : ℤ) +
            ((P - 1 - a).choose (n - a) : ℤ))) + (-1 : ℤ) ^ (n + 1) by
      simp only [mul_add, Finset.sum_add_distrib]
      ring]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [hpascal a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
  have hG : G = (P.choose (n + 1) : ℤ) - alternatingSegreCoeff P n := by
    unfold G alternatingSegreCoeff
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_mul]
    have hshift : (∑ a ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (a + 1) * ((P - (a + 1)).choose (n + 1 - (a + 1)) : ℤ)) =
        -(∑ a ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ a * ((P - 1 - a).choose (n - a) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      have hPa : P - (a + 1) = P - 1 - a := by omega
      have hna : n + 1 - (a + 1) = n - a := by omega
      rw [hPa, hna, pow_succ]
      ring
    rw [hshift]
    ring
  omega
theorem segreCoeff_alternating_choose (P u : ℕ) (hP : u + 1 ≤ P) :
    segreCoeff P u = ∑ a ∈ Finset.range (u + 1),
      (-1 : ℤ) ^ a * ((P - 1 - a).choose (u - a) : ℤ) := by
  change segreCoeff P u = alternatingSegreCoeff P u
  induction u with
  | zero => simp [segreCoeff, alternatingSegreCoeff]
  | succ u ih =>
    have hbound : u + 2 ≤ P := by omega
    rw [segreCoeff_succ, alternatingSegreCoeff_succ P u hbound,
      ih (by omega)]
noncomputable def shiftedSlicePower (e p t b : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (e - 1), shiftedSliceMoment e p t m * (-(m : ℚ)) ^ b
theorem shiftedSlicePower_expansion (e p t b : ℕ) (hbound : p + t + 2 ≤ e) :
    shiftedSlicePower e p t b = ∑ a ∈ Finset.range (p + 1),
      (p.choose a : ℚ) * (-1 : ℚ) ^ a * triangleMoment e a t (p - a + b) := by
  unfold shiftedSlicePower
  simp_rw [shiftedSliceMoment_expansion e p t _ hbound, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have hab : a + t + 2 ≤ e := by have := Finset.mem_range.mp ha; omega
  have hdegree : (triangleMomentPolynomial e a t).natDegree < e - 1 := by
    have hd := triangleMomentPolynomial_degree e a t hab
    omega
  rw [triangleMoment_eq_polynomialMoment e a t (p - a + b) hab,
    polynomialMoment_range (p - a + b) (e - 1) _ hdegree, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [pow_add]
  ring
theorem shiftedSlicePower_zero (e p t b : ℕ) (hbound : p + t + b + 2 < e) :
    shiftedSlicePower e p t b = 0 := by
  rw [shiftedSlicePower_expansion e p t b (by omega)]
  apply Finset.sum_eq_zero
  intro a ha
  have ha' : a ≤ p := by have := Finset.mem_range.mp ha; omega
  rw [triangleMoment_zero e a t (p - a + b) (by omega), mul_zero]
theorem shiftedSlicePower_top (e p t b : ℕ) (hbound : p + t + b + 2 = e) :
    shiftedSlicePower e p t b = ∑ a ∈ Finset.range (p + 1),
      (p.choose a : ℚ) * (-1 : ℚ) ^ a *
        ((a.factorial : ℚ) * (t.factorial : ℚ) * ((p - a + b).factorial : ℚ)) := by
  rw [shiftedSlicePower_expansion e p t b (by omega)]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ p := by have := Finset.mem_range.mp ha; omega
  rw [triangleMoment_top e a t (p - a + b) (by omega)]
noncomputable def shiftedSlicePolynomial (e p t : ℕ) (F : Polynomial ℚ) : ℚ :=
  ∑ m ∈ Finset.range (e - 1), shiftedSliceMoment e p t m * F.eval (m : ℚ)
theorem shiftedSlicePolynomial_expansion (e p t : ℕ) (F : Polynomial ℚ) :
    shiftedSlicePolynomial e p t F = ∑ b ∈ F.support,
      F.coeff b * (-1 : ℚ) ^ b * shiftedSlicePower e p t b := by
  have hexp : ∀ m : ℕ, F.eval (m : ℚ) =
      ∑ b ∈ F.support, F.coeff b * ((-1 : ℚ) ^ b * (-(m : ℚ)) ^ b) := by
    intro m
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply Finset.sum_congr rfl
    intro b _
    rw [← mul_pow]
    congr 2
    ring
  unfold shiftedSlicePolynomial shiftedSlicePower
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intros
  ring
theorem shiftedSlicePolynomial_top (e p t d : ℕ) (F : Polynomial ℚ)
    (hbound : p + t + d + 2 = e) (hF : F.natDegree ≤ d) :
    shiftedSlicePolynomial e p t F = F.coeff d * (-1 : ℚ) ^ d *
      ∑ a ∈ Finset.range (p + 1), (p.choose a : ℚ) * (-1 : ℚ) ^ a *
        ((a.factorial : ℚ) * (t.factorial : ℚ) * ((p - a + d).factorial : ℚ)) := by
  rw [shiftedSlicePolynomial_expansion, Finset.sum_eq_single d]
  · rw [shiftedSlicePower_top e p t d hbound]
  · intro b hb hbd
    have hb' : b < d := by
      have := (Polynomial.le_natDegree_of_mem_supp b hb).trans hF
      omega
    rw [shiftedSlicePower_zero e p t b (by omega), mul_zero]
  · intro hd
    have hc : F.coeff d = 0 := by simpa only [Polynomial.mem_support_iff, not_not] using hd
    rw [hc, zero_mul, zero_mul]
theorem shiftedSlicePolynomial_zero (e p t d : ℕ) (F : Polynomial ℚ)
    (hbound : p + t + d + 2 < e) (hF : F.natDegree ≤ d) :
    shiftedSlicePolynomial e p t F = 0 := by
  rw [shiftedSlicePolynomial_expansion]
  apply Finset.sum_eq_zero
  intro b hb
  have hb' := (Polynomial.le_natDegree_of_mem_supp b hb).trans hF
  rw [shiftedSlicePower_zero e p t b (by omega), mul_zero]
theorem factorial_segre_term (p d a : ℕ) (ha : a ≤ p) :
    (p.choose a : ℚ) * (a.factorial : ℚ) * ((p - a + d).factorial : ℚ) / (d.factorial : ℚ) =
      (p.factorial : ℚ) * ((d + p - a).choose (p - a) : ℚ) := by
  have h1 : (p.choose a : ℚ) * (a.factorial : ℚ) * ((p - a).factorial : ℚ) = (p.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have h2 : ((p - a + d).choose (p - a) : ℚ) * ((p - a).factorial : ℚ) *
      (d.factorial : ℚ) = ((p - a + d).factorial : ℚ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n := p - a + d) (k := p - a) (by omega)
    simpa only [Nat.add_sub_cancel_left, Nat.cast_mul] using (show
      ((p - a + d).choose (p - a) : ℚ) * ((p - a).factorial : ℚ) *
        ((p - a + d - (p - a)).factorial : ℚ) = ((p - a + d).factorial : ℚ) by exact_mod_cast hh)
  have hd : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  rw [show d + p - a = p - a + d by omega]
  apply (div_eq_iff hd).mpr
  rw [← h2]
  linear_combination (((p - a + d).choose (p - a) : ℚ) * (d.factorial : ℚ)) * h1
theorem normalized_shiftedSlicePolynomial_top (e p t d K j : ℕ) (F : Polynomial ℚ)
    (hbound : p + t + d + 2 = e) (hF : F.natDegree ≤ d)
    (hcoeff : F.coeff d = (-1 : ℚ) ^ d / ((K.factorial : ℚ) * (d.factorial : ℚ))) :
    (K.factorial : ℚ) * (j.factorial : ℚ) * ((t + j).choose j : ℚ) *
        shiftedSlicePolynomial e p t F =
      (p.factorial : ℚ) * ((t + j).factorial : ℚ) * (segreCoeff (d + p + 1) p : ℚ) := by
  rw [shiftedSlicePolynomial_top e p t d F hbound hF]
  have hK : (K.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
  have hd : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hlead : (K.factorial : ℚ) * F.coeff d * (-1 : ℚ) ^ d = 1 / (d.factorial : ℚ) := by
    rw [hcoeff]
    field_simp
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hq : (j.factorial : ℚ) * ((t + j).choose j : ℚ) * (t.factorial : ℚ) = ((t + j).factorial : ℚ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n := t + j) (k := j) (by omega)
    have hhQ : ((t + j).choose j : ℚ) * (j.factorial : ℚ) * (t.factorial : ℚ) = ((t + j).factorial : ℚ) := by
      exact_mod_cast (show (t + j).choose j * j.factorial * t.factorial = (t + j).factorial by
        simpa only [Nat.add_sub_cancel_right] using hh)
    nlinarith [hhQ]
  have hsegre : (segreCoeff (d + p + 1) p : ℚ) =
      ∑ a ∈ Finset.range (p + 1), (-1 : ℚ) ^ a * ((d + p - a).choose (p - a) : ℚ) := by
    have hh := segreCoeff_alternating_choose (d + p + 1) p (by omega)
    simpa only [Nat.add_sub_cancel_right] using (show (segreCoeff (d + p + 1) p : ℚ) =
      ∑ a ∈ Finset.range (p + 1), (-1 : ℚ) ^ a * ((d + p + 1 - 1 - a).choose (p - a) : ℚ) by exact_mod_cast hh)
  rw [hsegre]
  calc
    _ = ((j.factorial : ℚ) * ((t + j).choose j : ℚ)) *
        ((K.factorial : ℚ) * F.coeff d * (-1 : ℚ) ^ d) *
          ∑ a ∈ Finset.range (p + 1), (p.choose a : ℚ) * (-1 : ℚ) ^ a *
            ((a.factorial : ℚ) * (t.factorial : ℚ) * ((p - a + d).factorial : ℚ)) := by ring
    _ = _ := by
      rw [hlead, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have ha' : a ≤ p := by have := Finset.mem_range.mp ha; omega
      calc
        _ = ((j.factorial : ℚ) * ((t + j).choose j : ℚ) * (t.factorial : ℚ)) *
            (-1 : ℚ) ^ a * ((p.choose a : ℚ) * (a.factorial : ℚ) *
              ((p - a + d).factorial : ℚ) / (d.factorial : ℚ)) := by ring
        _ = _ := by rw [hq, factorial_segre_term p d a ha']; ring
theorem triangle_slice_sum (E m delta : ℕ) (hdelta : delta ≤ m) (hm : m ≤ E)
    (f : ℕ → ℕ → ℕ → ℚ) :
    (∑ k ∈ Finset.range (E + 1), ∑ l ∈ Finset.range (m + 1),
      ∑ beta ∈ Finset.range (m + 1),
        if delta + k + l + beta = m then f k l beta else 0) =
      ∑ k ∈ Finset.range (m - delta + 1), ∑ l ∈ Finset.range (m - delta - k + 1),
        f k l (m - delta - k - l) := by
  have hksub : Finset.range (m - delta + 1) ⊆ Finset.range (E + 1) := by
    apply Finset.range_mono
    omega
  calc
    _ = ∑ k ∈ Finset.range (m - delta + 1), ∑ l ∈ Finset.range (m + 1),
        ∑ beta ∈ Finset.range (m + 1),
          if delta + k + l + beta = m then f k l beta else 0 := by
      symm
      apply Finset.sum_subset hksub
      intro k _ hk
      have hk' : m - delta < k := by have := hk; simp only [Finset.mem_range, not_lt] at this; omega
      apply Finset.sum_eq_zero
      intro l _
      apply Finset.sum_eq_zero
      intro beta _
      simp only [if_neg (by omega : delta + k + l + beta ≠ m)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m - delta := by have := Finset.mem_range.mp hk; omega
      have hlsub : Finset.range (m - delta - k + 1) ⊆ Finset.range (m + 1) := by
        apply Finset.range_mono
        omega
      calc
        _ = ∑ l ∈ Finset.range (m - delta - k + 1),
            ∑ beta ∈ Finset.range (m + 1),
              if delta + k + l + beta = m then f k l beta else 0 := by
          symm
          apply Finset.sum_subset hlsub
          intro l _ hl
          have hl' : m - delta - k < l := by have := hl; simp only [Finset.mem_range, not_lt] at this; omega
          apply Finset.sum_eq_zero
          intro beta _
          simp only [if_neg (by omega : delta + k + l + beta ≠ m)]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro l hl
          have hl' : l ≤ m - delta - k := by have := Finset.mem_range.mp hl; omega
          rw [Finset.sum_eq_single (m - delta - k - l)]
          · simp only [if_pos (by omega : delta + k + l + (m - delta - k - l) = m)]
          · intro beta _ hb
            simp only [if_neg (by omega : delta + k + l + beta ≠ m)]
          · intro hnot
            exfalso
            apply hnot
            apply Finset.mem_range.mpr
            omega
theorem slice_summation_parts (e : ℕ) (he : 1 ≤ e) (A B : ℕ → ℚ) :
    (∑ m ∈ Finset.range e, (A m - if m = 0 then 0 else A (m - 1)) * B m) =
      (∑ m ∈ Finset.range (e - 1), A m * (B m - B (m + 1))) +
        A (e - 1) * B (e - 1) := by
  have heq : e = (e - 1) + 1 := by omega
  have hleft : (∑ m ∈ Finset.range e, A m * B m) =
      (∑ m ∈ Finset.range (e - 1), A m * B m) + A (e - 1) * B (e - 1) := by
    conv_lhs => rw [heq, Finset.sum_range_succ]
  have hright : (∑ m ∈ Finset.range e, (if m = 0 then 0 else A (m - 1)) * B m) =
      ∑ m ∈ Finset.range (e - 1), A m * B (m + 1) := by
    conv_lhs => rw [heq, Finset.sum_range_succ']
    simp only [ite_true, zero_mul, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false, add_zero]
  calc
    _ = (∑ m ∈ Finset.range e, A m * B m) -
        (∑ m ∈ Finset.range e, (if m = 0 then 0 else A (m - 1)) * B m) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ = _ := by
      rw [hleft, hright]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
noncomputable def signedExteriorSlice (e m delta p t : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (e + 1), ∑ l ∈ Finset.range (m + 1),
    ∑ beta ∈ Finset.range (m + 1),
      if delta + k + l + beta = m then
        (-1 : ℚ) ^ (delta + k) * (e.choose k : ℚ) *
          (-((k : ℚ) + 2 * (l : ℚ) + (beta : ℚ))) ^ p * (beta : ℚ) ^ t
      else 0
theorem signedExteriorSlice_eq (e m delta p t : ℕ) (hdelta : delta ≤ m) (hm : m ≤ e) :
    signedExteriorSlice e m delta p t = (-1 : ℚ) ^ delta *
      shiftedSliceMoment e p t (m - delta) := by
  unfold signedExteriorSlice
  rw [triangle_slice_sum e m delta hdelta hm]
  unfold shiftedSliceMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hk' : k ≤ m - delta := by have := Finset.mem_range.mp hk; omega
  have hl' : l ≤ m - delta - k := by have := Finset.mem_range.mp hl; omega
  have hsum : (k : ℚ) + (l : ℚ) + ((m - delta - k - l : ℕ) : ℚ) = (m - delta : ℕ) := by
    exact_mod_cast (show k + l + (m - delta - k - l) = m - delta by omega)
  have hshift : -((k : ℚ) + 2 * (l : ℚ) + ((m - delta - k - l : ℕ) : ℚ)) =
      -((m - delta : ℕ) : ℚ) - (l : ℚ) := by linarith
  rw [hshift, pow_add]
  ring
theorem signedExteriorSlice_zero (e p t : ℕ) : signedExteriorSlice e 0 1 p t = 0 := by
  unfold signedExteriorSlice
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro beta _
  simp only [if_neg (by omega : 1 + k + l + beta ≠ 0)]
theorem signedExteriorSlice_pair (e m p t : ℕ) (hm : m ≤ e) :
    signedExteriorSlice e m 0 p t + signedExteriorSlice e m 1 p t =
      shiftedSliceMoment e p t m - if m = 0 then 0 else shiftedSliceMoment e p t (m - 1) := by
  rw [signedExteriorSlice_eq e m 0 p t (by omega) hm]
  simp only [pow_zero, Nat.sub_zero, one_mul]
  by_cases hm0 : m = 0
  · subst m
    rw [signedExteriorSlice_zero]
    simp
  · rw [signedExteriorSlice_eq e m 1 p t (by omega) hm, if_neg hm0]
    simp only [pow_one, neg_one_mul]
    ring
end DistinctDistances.TrackB.IncidenceMoments
end
