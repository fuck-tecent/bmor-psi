import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdGen
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdGen2

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFdGen3 at 47fa4090b. -/

open nonZeroDivisors

namespace PsiFibrePluriRank

noncomputable section

section Diff

variable {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K]
  {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra A F] [IsFractionRing A F]
  [Algebra A K] [IsScalarTower A F K]
  {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
  [IsIntegralClosure S A K] [IsFractionRing S K] [Module.Finite A S] [Module.IsTorsionFree A S]

variable (F K) in
include F K in
theorem not_dvd_different_of_trace {p : Ideal A} (I Q : Ideal S)
    (hP : I * Q = Ideal.map (algebraMap A S) p)
    (x : S) (hxQ : x ∈ Q) (hx : Algebra.intTrace A S x ∉ p) :
    ¬ I ∣ differentIdeal A S := by
  rw [Ideal.dvd_iff_le]
  intro H
  replace H := (mul_le_mul_left H Q).trans_eq hP
  replace H := (FractionalIdeal.coeIdeal_le_coeIdeal' _ (P := K) le_rfl).mpr H
  rw [FractionalIdeal.coeIdeal_mul, coeIdeal_differentIdeal A F] at H
  replace H := mul_le_mul_right H (FractionalIdeal.dual A F 1)
  have hne : (1 : FractionalIdeal S⁰ K) ≠ 0 := one_ne_zero
  rw [mul_inv_cancel_left₀ (FractionalIdeal.dual_ne_zero A F hne)] at H
  apply hx
  suffices Algebra.trace F K (algebraMap S K x) ∈ (p : FractionalIdeal A⁰ F) by
    obtain ⟨y, hy, e⟩ := this
    rw [← Algebra.algebraMap_intTrace (A := A), Algebra.linearMap_apply,
      (IsLocalization.injective _ le_rfl).eq_iff] at e
    exact e ▸ hy
  refine FractionalIdeal.mul_induction_on (H ⟨_, hxQ, rfl⟩) ?_ ?_
  · rintro x hx _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction generalizing x with
    | mem y h =>
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨z, hz⟩ :=
        (FractionalIdeal.mem_dual (by simp)).mp hx 1 ⟨1, trivial, (algebraMap S K).map_one⟩
      simp only [Algebra.traceForm_apply, mul_one] at hz
      refine ⟨z * y, Ideal.mul_mem_left _ _ hy, ?_⟩
      rw [Algebra.linearMap_apply, Algebra.linearMap_apply, mul_comm x,
        ← IsScalarTower.algebraMap_apply,
        ← Algebra.smul_def, LinearMap.map_smul_of_tower, ← hz,
        Algebra.smul_def, map_mul, mul_comm]
    | zero => simp
    | add y z _ _ hy hz =>
      simp only [map_add, mul_add]
      exact Submodule.add_mem _ (hy x hx) (hz x hx)
    | smul y z hz IH =>
      simpa [Algebra.smul_def, mul_assoc, -FractionalIdeal.mem_coeIdeal, mul_left_comm x] using
        IH _ (Submodule.smul_mem _ y hx)
  · simp only [map_add]
    exact fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂

omit [IsDedekindDomain A] [Module.Finite A S] [Module.IsTorsionFree A S] in
lemma GenAt_primeOf {R : ValuationSubring K} (hR : PlA A R) {ϖ : K} (hϖ0 : ϖ ≠ 0)
    (hϖ : ϖ ∈ R.nonunits) (hϖu : ∀ z ∈ R.nonunits, ϖ⁻¹ * z ∈ R) :
    GenAt R ((primeOf S R hR : Ideal S) : FractionalIdeal S⁰ K) ϖ := by
  refine ⟨hϖ0, ?_, ?_⟩
  · intro j hj
    obtain ⟨s, hs, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hj
    exact hϖu _ hs
  · obtain ⟨a, u, hu, he⟩ := (mem_iff_exists_frac (S := S) hR ϖ).1 (vs_nonunits_mem hϖ)
    have huK : algebraMap S K u ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 (fun h0 => hu (h0 ▸ Ideal.zero_mem _))
    have haK : algebraMap S K a ≠ 0 := by
      intro h0; rw [h0, zero_mul] at he; exact hϖ0 he
    refine ⟨algebraMap S K a, (FractionalIdeal.mem_coeIdeal _).2 ⟨a, ?_, rfl⟩, haK, ?_⟩
    · rw [mem_primeOf]
      have : algebraMap S K a = algebraMap S K u * ϖ := by rw [he]; field_simp
      rw [this]; exact vs_mul_mem_nonunits (S_mem_of_PlA hR u) hϖ
    · have : ϖ * (algebraMap S K a)⁻¹ = (algebraMap S K u)⁻¹ := by rw [he]; field_simp
      rw [this]; exact vs_unit_of_not_nonunits huK hu

omit [IsDedekindDomain A] [Module.Finite A S] [Module.IsTorsionFree A S] [IsDedekindDomain S] in
lemma GenAt_coprime {R : ValuationSubring K} (hR : PlA A R) (Q : Ideal S)
    (hQ : ¬ Q ≤ primeOf S R hR) : GenAt R ((Q : Ideal S) : FractionalIdeal S⁰ K) 1 := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · intro j hj
    obtain ⟨s, _, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hj
    simpa using S_mem_of_PlA hR s
  · obtain ⟨q, hq, hqP⟩ := Set.not_subset.1 hQ
    have hqK : algebraMap S K q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 (fun h0 => hqP (h0 ▸ Ideal.zero_mem _))
    refine ⟨algebraMap S K q, (FractionalIdeal.mem_coeIdeal _).2 ⟨q, hq, rfl⟩, hqK, ?_⟩
    rw [one_mul]; exact vs_unit_of_not_nonunits hqK hqP

variable (F) in
include F in
theorem diff_exponent {R : ValuationSubring K} (hR : PlA A R) {ϖ : K} (hϖ0 : ϖ ≠ 0)
    (hϖ : ϖ ∈ R.nonunits) (hϖu : ∀ z ∈ R.nonunits, ϖ⁻¹ * z ∈ R)
    (hchar : CharZero (A ⧸ (primeOf S R hR).under A)) :
    ∃ n : ℕ, 1 ≤ n ∧
      GenAt R ((Ideal.map (algebraMap A S) ((primeOf S R hR).under A) : Ideal S) :
        FractionalIdeal S⁰ K) (ϖ ^ n) ∧
      GenAt R ((differentIdeal A S : Ideal S) : FractionalIdeal S⁰ K) (ϖ ^ (n - 1)) := by
  set P := primeOf S R hR with hPdef
  have hPm : P.IsMaximal := primeOf_isMaximal hR
  have hint : Algebra.IsIntegral A S := IsIntegralClosure.isIntegral_algebra A K
  set p := P.under A with hpdef
  have hpm : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  have hp : p ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot (primeOf_ne_bot hR)
  have hinj : Function.Injective (algebraMap A S) := FaithfulSMul.algebraMap_injective A S
  have hpS : Ideal.map (algebraMap A S) p ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hp
  obtain ⟨Q, hPQ, heq⟩ := Ideal.eq_prime_pow_mul_coprime hpS P
  set r := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.map (algebraMap A S) p))
  have hle : Ideal.map (algebraMap A S) p ≤ P := Ideal.map_comap_le
  have hQP : ¬ Q ≤ P := by
    intro h
    rw [sup_eq_left.2 h] at hPQ
    exact hPm.ne_top hPQ
  have hr : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    rw [this, pow_zero, one_mul] at heq
    exact hQP (heq ▸ hle)
  have hGP := GenAt_primeOf (S := S) hR hϖ0 hϖ hϖu
  have hSR := S_mem_of_PlA (S := S) hR
  -- the different
  have hdvd : P ^ (r - 1) ∣ differentIdeal A S :=
    pow_sub_one_dvd_differentIdeal_aux A F K P hp (Dvd.intro Q heq.symm)
  have hcop : IsCoprime (P ^ r) Q := (Ideal.isCoprime_iff_sup_eq.2 hPQ).pow_left
  have hndvd : ¬ P ^ r ∣ differentIdeal A S := by
    obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.1 hcop
    refine not_dvd_different_of_trace F K (P ^ r) Q heq.symm b hb ?_
    let := Ideal.Quotient.field p
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain]
    have hle1 : p ≤ (P ^ r).comap (algebraMap A S) := by
      rw [Ideal.map_le_iff_le_comap.symm, heq]; exact Ideal.mul_le_left
    have hle2 : p ≤ Q.comap (algebraMap A S) := by
      rw [Ideal.map_le_iff_le_comap.symm, heq]; exact Ideal.mul_le_right
    let i1 : Algebra (A ⧸ p) (S ⧸ P ^ r) := Ideal.Quotient.algebraQuotientOfLEComap hle1
    let i2 : Algebra (A ⧸ p) (S ⧸ Q) := Ideal.Quotient.algebraQuotientOfLEComap hle2
    have : IsScalarTower A (A ⧸ p) (S ⧸ P ^ r) := .of_algebraMap_eq' rfl
    have : IsScalarTower A (A ⧸ p) (S ⧸ Q) := .of_algebraMap_eq' rfl
    have : Module.Finite (A ⧸ p) (S ⧸ P ^ r) := .of_restrictScalars_finite A _ _
    have : Module.Finite (A ⧸ p) (S ⧸ Q) := .of_restrictScalars_finite A _ _
    let e : (S ⧸ Ideal.map (algebraMap A S) p) ≃ₐ[A ⧸ p] ((S ⧸ P ^ r) × S ⧸ Q) :=
      { __ := (Ideal.quotEquivOfEq heq).trans (Ideal.quotientMulEquivQuotientProd _ _ hcop),
        commutes' := Quotient.ind fun _ ↦ rfl }
    have he1 : e (Ideal.Quotient.mk _ b) = (1, 0) := by
      have h1 : Ideal.Quotient.mk (P ^ r) b = 1 := by
        rw [← map_one (Ideal.Quotient.mk (P ^ r)), Ideal.Quotient.eq]
        have hb1 : b - 1 = -a := by rw [← hab]; ring
        rw [hb1]; exact (Ideal.neg_mem_iff _).2 ha
      have h2 : Ideal.Quotient.mk Q b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hb
      simp only [e]
      ext
      · exact h1
      · exact h2
    rw [← Algebra.trace_eq_of_algEquiv e, he1, Algebra.trace_prod_apply, map_zero, add_zero]
    have hnt : Nontrivial (S ⧸ P ^ r) := Ideal.Quotient.nontrivial_iff.2 (by
      intro htop
      have : P ^ r ≤ P := Ideal.pow_le_self (by omega)
      exact hPm.ne_top (top_le_iff.1 (htop ▸ this)))
    have h1 : (1 : S ⧸ P ^ r) = algebraMap (A ⧸ p) (S ⧸ P ^ r) 1 := (map_one _).symm
    rw [h1, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  obtain ⟨Q', hQ'⟩ := hdvd
  have hQ'P : ¬ Q' ≤ P := by
    intro h
    apply hndvd
    rw [hQ']
    have : P ^ r = P ^ (r - 1) * P := by rw [← pow_succ]; congr 1; omega
    rw [this]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 h)
  refine ⟨r, hr, ?_, ?_⟩
  · rw [heq, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow, ← mul_one (ϖ ^ r)]
    exact GenAt_mul (GenAt_pow hSR hGP r) (GenAt_coprime hR Q hQP)
  · rw [hQ', FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow, ← mul_one (ϖ ^ (r - 1))]
    exact GenAt_mul (GenAt_pow hSR hGP (r - 1)) (GenAt_coprime hR Q' hQ'P)

lemma exists_unif {R : ValuationSubring K} (h : IsDiscreteValuationRing R) :
    ∃ ϖ : K, ϖ ≠ 0 ∧ ϖ ∈ R.nonunits ∧ ∀ z ∈ R.nonunits, ϖ⁻¹ * z ∈ R := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hsp := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := by
    intro h0; exact hϖ.ne_zero (Subtype.ext h0)
  refine ⟨ϖ, hϖ0, ?_, ?_⟩
  · rw [ValuationSubring.coe_mem_nonunits_iff, hsp]
    exact Ideal.mem_span_singleton_self _
  · intro z hz
    have hzR : z ∈ R := vs_nonunits_mem hz
    have : (⟨z, hzR⟩ : R) ∈ IsLocalRing.maximalIdeal R :=
      ValuationSubring.coe_mem_nonunits_iff.1 hz
    rw [hsp, Ideal.mem_span_singleton'] at this
    obtain ⟨c, hc⟩ := this
    have hc' : (c : K) * ϖ = z := congrArg Subtype.val hc
    rw [← hc']
    convert c.2 using 1
    field_simp

variable (F) in
include F in
/-- the generic duality: trace dual of the lattice of weights a^m is the lattice of weights a^(1-m) -/
theorem dual_lat (hchar : ∀ p : Ideal A, p.IsMaximal → CharZero (A ⧸ p))
    (hdvr : ∀ R : ValuationSubring K, PlA A R → IsDiscreteValuationRing R)
    (a : ValuationSubring K → K)
    (HW : ∀ R : ValuationSubring K, (hR : PlA A R) → a R ≠ 0 ∧ ∀ ϖ : K, ϖ ≠ 0 → ϖ ∈ R.nonunits →
      (∀ z ∈ R.nonunits, ϖ⁻¹ * z ∈ R) → ∀ n : ℕ, 1 ≤ n →
      GenAt R ((Ideal.map (algebraMap A S) ((primeOf S R hR).under A) : Ideal S) :
        FractionalIdeal S⁰ K) (ϖ ^ n) →
      ϖ ^ (n - 1) * a R ∈ R ∧ (ϖ ^ (n - 1) * a R)⁻¹ ∈ R)
    (m : ℤ) (w : K) :
    (∀ x : K, (∀ R, PlA A R → (a R ^ m)⁻¹ * x ∈ R) →
      Algebra.trace F K (x * w) ∈ (algebraMap A F).range) ↔
      ∀ R, PlA A R → (a R ^ (1 - m))⁻¹ * w ∈ R := by
  set E : FractionalIdeal S⁰ K := FractionalIdeal.dual A F 1 with hEdef
  have hE0 : E ≠ 0 := FractionalIdeal.dual_ne_zero A F one_ne_zero
  have hD : ((differentIdeal A S : Ideal S) : FractionalIdeal S⁰ K) = E⁻¹ :=
    coeIdeal_differentIdeal A F K S
  have hD0 : ((differentIdeal A S : Ideal S) : FractionalIdeal S⁰ K) ≠ 0 := by
    rw [hD]; exact inv_ne_zero hE0
  have hGen : ∀ R, PlA A R → GenAt R E (a R) := by
    intro R hR
    obtain ⟨ϖ, hϖ0, hϖ, hϖu⟩ := exists_unif (hdvr R hR)
    have hpm : ((primeOf S R hR).under A).IsMaximal := by
      have := primeOf_isMaximal (S := S) hR
      have : Algebra.IsIntegral A S := IsIntegralClosure.isIntegral_algebra A K
      exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal _
    obtain ⟨n, hn, h1, h2⟩ := diff_exponent F hR hϖ0 hϖ hϖu (hchar _ hpm)
    obtain ⟨ha0, hW⟩ := HW R hR
    obtain ⟨c1, c2⟩ := hW ϖ hϖ0 hϖ hϖu n hn h1
    have h3 := GenAt_inv (S_mem_of_PlA hR) hD0 h2
    rw [hD, inv_inv] at h3
    refine GenAt_congr h3 ha0 ?_ ?_
    · rw [inv_inv]; exact c1
    · convert c2 using 1; rw [mul_inv, mul_comm]
  have hmem : ∀ j : ℤ, ∀ x : K, x ∈ E ^ j ↔ ∀ R, PlA A R → (a R ^ j)⁻¹ * x ∈ R := by
    intro j x
    exact mem_iff_GenAt (zpow_ne_zero j hE0) (fun R => a R ^ j)
      (fun R hR => GenAt_zpow (S_mem_of_PlA hR) hE0 (hGen R hR) j) x
  have hdual : FractionalIdeal.dual A F (E ^ m) = E ^ (1 - m) := by
    rw [FractionalIdeal.dual_eq_mul_inv, ← hEdef, ← zpow_neg, sub_eq_add_neg,
      zpow_one_add₀ hE0]
  rw [← hmem, ← hdual, FractionalIdeal.mem_dual (zpow_ne_zero m hE0)]
  constructor
  · intro h x hx
    rw [Algebra.traceForm_apply, mul_comm]
    exact h x ((hmem m x).1 hx)
  · intro h x hx
    have := h x ((hmem m x).2 hx)
    rwa [Algebra.traceForm_apply, mul_comm] at this

end Diff

end

end PsiFibrePluriRank
