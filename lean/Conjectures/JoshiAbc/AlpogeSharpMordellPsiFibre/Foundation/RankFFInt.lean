import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdGen
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFOinf

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFInt at 47fa4090b. -/

open nonZeroDivisors Polynomial

namespace PsiFibrePluriRank

noncomputable section

section Int

variable {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra A K]
  {S : Type} [CommRing S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
  [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S]

lemma primeOf_inj {R R' : ValuationSubring K} (hR : PlA A R) (hR' : PlA A R')
    (h : primeOf S R hR = primeOf S R' hR') : R = R' := by
  ext x
  rw [mem_iff_exists_frac (S := S) hR, mem_iff_exists_frac (S := S) hR', h]

lemma mem_iff_mem_locAt {R : ValuationSubring K} (hR : PlA A R) (x : K) :
    haveI := primeOf_isPrime (S := S) hR
    x ∈ R ↔ x ∈ locAt (K := K) (primeOf S R hR) := by
  have := primeOf_isPrime (S := S) hR
  rw [mem_iff_exists_frac (S := S) hR, mem_locAt]

theorem place_isDVR (S : Type) [CommRing S] [Algebra A S] [Algebra S K]
    [IsScalarTower A S K] [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S]
    {R : ValuationSubring K} (hR : PlA A R) : IsDiscreteValuationRing R := by
  have := primeOf_isPrime (S := S) hR
  have : IsDiscreteValuationRing (locAt (K := K) (primeOf S R hR)) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S (primeOf_ne_bot hR) _
  have h : (locAt (K := K) (primeOf S R hR)).toSubring = R.toSubring := by
    ext x; exact (mem_iff_mem_locAt (S := S) hR x).symm
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.subringCongr h)

theorem finite_nonunit (s : S) (hs : s ≠ 0) :
    {R : ValuationSubring K | PlA A R ∧ algebraMap S K s ∈ R.nonunits}.Finite := by
  classical
  let f : ValuationSubring K → Ideal S := fun R => if h : PlA A R then primeOf S R h else ⊥
  have hI : (Ideal.span {s} : Ideal S) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hs
  have hfin := Ideal.finite_factors hI
  refine Set.Finite.of_finite_image (f := f) ((hfin.image (fun v => v.asIdeal)).subset ?_) ?_
  · rintro _ ⟨R, ⟨hR, hsR⟩, rfl⟩
    refine ⟨⟨primeOf S R hR, primeOf_isPrime hR, primeOf_ne_bot hR⟩, ?_, ?_⟩
    · show primeOf S R hR ∣ Ideal.span {s}
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, mem_primeOf]; exact hsR
    · simp [f, hR]
  · rintro R ⟨hR, _⟩ R' ⟨hR', _⟩ h
    simp only [f, hR, hR', dite_eq_left] at h
    exact primeOf_inj hR hR' h

theorem finite_PlA_mem (S : Type) [CommRing S] [Algebra A S] [Algebra S K]
    [IsScalarTower A S K] [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S]
    (a : A) (ha : algebraMap A K a ≠ 0) :
    {R : ValuationSubring K | PlA A R ∧ algebraMap A K a ∈ R.nonunits}.Finite := by
  have h := finite_nonunit (K := K) (A := A) (S := S) (algebraMap A S a) (by
    intro h0; apply ha; rw [IsScalarTower.algebraMap_apply A S K, h0, map_zero])
  simpa [← IsScalarTower.algebraMap_apply A S K] using h

lemma exists_pow_div_mem (S : Type) [CommRing S] [Algebra A S] [Algebra S K]
    [IsScalarTower A S K] [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S]
    {R : ValuationSubring K} (hR : PlA A R) {a : K} (ha : a ∈ R.nonunits)
    {e : K} (he : e ≠ 0) : ∃ n : ℕ, e⁻¹ * a ^ n ∈ R := by
  have := place_isDVR S hR
  obtain ⟨α, β, hβ, rfl⟩ := IsFractionRing.div_surjective (A := S) e
  have hα : algebraMap S K α ≠ 0 := by intro h; apply he; simp [h]
  let αR : R := ⟨algebraMap S K α, S_mem_of_PlA hR α⟩
  have hαR : αR ≠ 0 := fun h => hα (congrArg Subtype.val h)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (s := Ideal.span {αR}) (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hαR) hϖ
  let aR : R := ⟨a, vs_nonunits_mem ha⟩
  have haM : aR ∈ IsLocalRing.maximalIdeal R := (ValuationSubring.coe_mem_nonunits_iff).1 ha
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton] at haM
  have hpow : aR ^ m ∈ Ideal.span {αR} := by
    rw [hm, Ideal.mem_span_singleton]; exact pow_dvd_pow_of_dvd haM m
  rw [Ideal.mem_span_singleton] at hpow
  obtain ⟨ℓ, hℓ⟩ := hpow
  refine ⟨m, ?_⟩
  have hℓK : a ^ m = algebraMap S K α * (ℓ : K) := congrArg Subtype.val hℓ
  have hβK : algebraMap S K β ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 (nonZeroDivisors.ne_zero hβ)
  rw [hℓK]
  have : (algebraMap S K α / algebraMap S K β)⁻¹ * (algebraMap S K α * (ℓ : K)) =
      algebraMap S K β * (ℓ : K) := by field_simp
  rw [this]
  exact mul_mem (S_mem_of_PlA hR β) ℓ.2

/-- the ideal of s in S with e⁻¹ s ∈ R -/
def idealOf (R : ValuationSubring K) (hR : PlA A R) (e : K) : Ideal S where
  carrier := {s | e⁻¹ * algebraMap S K s ∈ R}
  zero_mem' := (by simp); add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
    exact add_mem ha hb
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    rw [mul_left_comm]
    exact mul_mem (S_mem_of_PlA hR c) ha

omit [IsFractionRing S K] [IsDedekindDomain S] in
lemma mem_idealOf {R : ValuationSubring K} (hR : PlA A R) (e : K) (s : S) :
    s ∈ idealOf (S := S) R hR e ↔ e⁻¹ * algebraMap S K s ∈ R := Iff.rfl

lemma idealOf_coprime {R R' : ValuationSubring K} (hR : PlA A R) (hR' : PlA A R') (hne : R ≠ R')
    {e e' : K} (he : e ≠ 0) (he' : e' ≠ 0) :
    IsCoprime (idealOf (S := S) R hR e) (idealOf (S := S) R' hR' e') := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ htop
  have key : ∀ (R : ValuationSubring K) (hR : PlA A R) (e : K), e ≠ 0 →
      idealOf (S := S) R hR e ≤ Q → primeOf S R hR = Q := by
    intro R hR e he hI
    by_contra hPQ
    have hmax := primeOf_isMaximal (S := S) hR
    have hnle : ¬ primeOf S R hR ≤ Q := fun h => hPQ (hmax.eq_of_le hQ.ne_top h)
    obtain ⟨a, haP, haQ⟩ := Set.not_subset.1 hnle
    obtain ⟨n, hn⟩ := exists_pow_div_mem S hR ((mem_primeOf hR a).1 haP) he
    have hmem : a ^ n ∈ idealOf (S := S) R hR e := by
      rw [mem_idealOf, map_pow]; exact hn
    exact haQ (hQ.isPrime.mem_of_pow_mem n (hI hmem))
  have h1 := key R hR e he (le_sup_left.trans hle)
  have h2 := key R' hR' e' he' (le_sup_right.trans hle)
  exact hne (primeOf_inj hR hR' (h1.trans h2.symm))

theorem approx (S : Type) [CommRing S] [Algebra A S] [Algebra S K]
    [IsScalarTower A S K] [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S]
    (T : Finset (ValuationSubring K)) (hT : ∀ R ∈ T, PlA A R)
    (y c : ValuationSubring K → K) (hc : ∀ R ∈ T, c R ≠ 0) :
    ∃ x : K, (∀ R ∈ T, (c R)⁻¹ * (x - y R) ∈ R) ∧ ∀ R, PlA A R → R ∉ T → x ∈ R := by
  classical
  obtain ⟨⟨d, hd⟩, hdint⟩ := IsLocalization.exist_integer_multiples_of_finset S⁰ (T.image y)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  set dK := algebraMap S K d with hdK
  have hdK0 : dK ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 hd0
  have hint : ∀ R ∈ T, ∃ z : S, algebraMap S K z = dK * y R := by
    intro R hR
    obtain ⟨z, hz⟩ := hdint (y R) (Finset.mem_image_of_mem y hR)
    exact ⟨z, by rw [hz, Algebra.smul_def]⟩
  have hD := finite_nonunit (A := A) (K := K) d hd0
  set U : Finset (ValuationSubring K) := T ∪ hD.toFinset with hUdef
  have hU : ∀ R ∈ U, PlA A R := by
    intro R hR
    rcases Finset.mem_union.1 hR with h | h
    · exact hT R h
    · exact ((Set.Finite.mem_toFinset hD).1 h).1
  let e : ValuationSubring K → K := fun R => if R ∈ T then dK * c R else dK
  have he : ∀ R ∈ U, e R ≠ 0 := by
    intro R hR
    by_cases h : R ∈ T
    · simp only [e, h, ite_true]; exact mul_ne_zero hdK0 (hc R h)
    · simp only [e, h, ite_false]; exact hdK0
  let zt : ValuationSubring K → S := fun R => if h : R ∈ T then (hint R h).choose else 0
  let I : U → Ideal S := fun i => idealOf (S := S) i.1 (hU i.1 i.2) (e i.1)
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    exact idealOf_coprime (hU i.1 i.2) (hU j.1 j.2) (fun h => hij (Subtype.ext h))
      (he i.1 i.2) (he j.1 j.2)
  obtain ⟨z, hz⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun i => zt i.1)
  refine ⟨algebraMap S K z * dK⁻¹, ?_, ?_⟩
  · intro R hR
    have h1 := hz ⟨R, Finset.mem_union_left _ hR⟩
    change (e R)⁻¹ * algebraMap S K (z - zt R) ∈ R at h1
    have hzt : algebraMap S K (zt R) = dK * y R := by
      simp only [zt, hR, dite_eq_left]; exact (hint R hR).choose_spec
    simp only [e, hR, ite_true, map_sub, hzt] at h1
    have heq : (c R)⁻¹ * (algebraMap S K z * dK⁻¹ - y R) =
        (dK * c R)⁻¹ * (algebraMap S K z - dK * y R) := by
      field_simp [hc R hR]
    rw [heq]; exact h1
  · intro R hR hRT
    by_cases hRD : dK ∈ R.nonunits
    · have hRU : R ∈ U := Finset.mem_union_right _ ((Set.Finite.mem_toFinset hD).2 ⟨hR, hRD⟩)
      have h1 := hz ⟨R, hRU⟩
      change (e R)⁻¹ * algebraMap S K (z - zt R) ∈ R at h1
      simp only [e, zt, hRT, ite_false, dite_eq_right, not_false_eq_true, sub_zero] at h1
      rw [mul_comm]; exact h1
    · exact mul_mem (S_mem_of_PlA hR z) (vs_unit_of_not_nonunits hdK0 hRD)

end Int

section DVR

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

/-- every place is a DVR -/
theorem FFP_dvr (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsPlace k K R) :
    IsDiscreteValuationRing R := by
  have := hS.fin
  have := hS.charZero
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  by_cases ht : tt k K ∈ R
  · exact place_isDVR (integralClosure k[X] K) ((plA_poly_iff R).2 ⟨hR, ht⟩)
  · exact place_isDVR (integralClosure (Oinf k) K) ((plA_Oinf_iff R).2 ⟨hR, ht⟩)

end DVR

end

end PsiFibrePluriRank
