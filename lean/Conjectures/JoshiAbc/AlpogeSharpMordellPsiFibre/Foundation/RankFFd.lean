import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFPlaces
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFOinf
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFInt
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdGen3
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdDiff
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdRes
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdOinf

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFd at 47fa4090b. -/

open Polynomial nonZeroDivisors

namespace PsiFibrePluriRank

noncomputable section

section Aux

variable {K : Type} [Field K]

lemma vs_unit_of_mem_not_nonunits {R : ValuationSubring K} {x : K} (hx : x ∈ R)
    (hx' : x ∉ R.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ R := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx' R.nonunits.zero_mem
  exact ⟨hx0, vs_unit_of_not_nonunits hx0 hx'⟩

variable {S : Type} [CommRing S] [IsDomain S] [Algebra S K] [IsFractionRing S K]

omit [IsDomain S] [IsFractionRing S K] in
lemma GenAt_span_singleton {R : ValuationSubring K} (hSR : ∀ s : S, algebraMap S K s ∈ R)
    (x : S) (hx : algebraMap S K x ≠ 0) :
    GenAt R ((Ideal.span {x} : Ideal S) : FractionalIdeal S⁰ K) (algebraMap S K x) := by
  refine ⟨hx, ?_, algebraMap S K x, ?_, hx, by rw [mul_inv_cancel₀ hx]; exact R.one_mem⟩
  · intro j hj
    obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hj
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, mul_comm (algebraMap S K c), ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    exact hSR c
  · exact (FractionalIdeal.mem_coeIdeal _).2 ⟨x, Ideal.mem_span_singleton_self x, rfl⟩

end Aux

section Fin

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

lemma algebraMap_poly_K (p : k[X]) : algebraMap k[X] K p = aeval (tt k K) p :=
  algebraMap_poly_eq_aeval p

omit [Algebra k K] [IsScalarTower k (RatFunc k) K] in
lemma algebraMap_poly_K_injective : Function.Injective (algebraMap k[X] K) := by
  intro a b h
  have h' : algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) a) =
      algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) b) := h
  exact IsFractionRing.injective k[X] (RatFunc k) ((algebraMap (RatFunc k) K).injective h')

lemma mem_Mm (m : ℤ) (h : K) :
    h ∈ Mm k K m ↔ ∀ R : ValuationSubring K, PlA k[X] R → (wR k K R ^ m)⁻¹ * h ∈ R := by
  simp only [Mm, Submodule.mem_iInf]
  constructor
  · intro H R hR
    obtain ⟨hP, ht⟩ := (plA_poly_iff R).1 hR
    exact H R hP ht
  · intro H R hP ht
    exact H R ((plA_poly_iff R).2 ⟨hP, ht⟩)

variable [CharZero k] [FiniteDimensional (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]

lemma HW_fin (hS : FFSetting k K) (R : ValuationSubring K) (hR : PlA k[X] R) :
    wR k K R ≠ 0 ∧ ∀ ϖ : K, ϖ ≠ 0 → ϖ ∈ R.nonunits →
      (∀ z ∈ R.nonunits, ϖ⁻¹ * z ∈ R) → ∀ n : ℕ, 1 ≤ n →
      GenAt R ((Ideal.map (algebraMap k[X] (integralClosure k[X] K))
        ((primeOf (integralClosure k[X] K) R hR).under k[X]) : Ideal (integralClosure k[X] K)) :
        FractionalIdeal (integralClosure k[X] K)⁰ K) (ϖ ^ n) →
      ϖ ^ (n - 1) * wR k K R ∈ R ∧ (ϖ ^ (n - 1) * wR k K R)⁻¹ ∈ R := by
  set S := integralClosure k[X] K
  obtain ⟨⟨hk, hRtop⟩, ht⟩ := (plA_poly_iff R).1 hR
  have hPl : IsPlace k K R := ⟨hk, hRtop⟩
  obtain ⟨hπR, hgen, hπw, hw0⟩ := FFP_piR hS R hPl
  refine ⟨hw0, ?_⟩
  intro ϖ hϖ0 hϖ hϖu n hn hG
  set P := primeOf S R hR
  have hPm : P.IsMaximal := primeOf_isMaximal hR
  have hint : Algebra.IsIntegral k[X] S := IsIntegralClosure.isIntegral_algebra k[X] K
  set p := P.under k[X]
  have hp : p ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot (primeOf_ne_bot hR)
  have : p.IsPrime := Ideal.IsPrime.under k[X] P
  set q := Submodule.IsPrincipal.generator p
  have hpq : p = Ideal.span {q} := (Ideal.span_singleton_generator p).symm
  have hq0 : q ≠ 0 := by
    intro h0; apply hp; rw [hpq, h0, Ideal.span_singleton_eq_bot]
  have hqirr : Irreducible q := by
    have : (Ideal.span {q}).IsPrime := hpq ▸ inferInstance
    exact ((Ideal.span_singleton_prime hq0).1 this).irreducible
  set x : K := algebraMap k[X] K q with hxdef
  have hx0 : x ≠ 0 := by
    rw [hxdef]; intro h0
    exact hq0 (algebraMap_poly_K_injective (h0.trans (map_zero _).symm))
  have hxS : algebraMap S K (algebraMap k[X] S q) = x := (IsScalarTower.algebraMap_apply k[X] S K q).symm
  have hGx : GenAt R ((Ideal.map (algebraMap k[X] S) p : Ideal S) : FractionalIdeal S⁰ K) x := by
    rw [hpq, Ideal.map_span, Set.image_singleton, ← hxS]
    exact GenAt_span_singleton (S_mem_of_PlA hR) _ (by rw [hxS]; exact hx0)
  have hx1 : (ϖ ^ n)⁻¹ * x ∈ R := GenAt_unique hG hGx
  have hx2 : x⁻¹ * ϖ ^ n ∈ R := GenAt_unique hGx hG
  have hxt : x = aeval (tt k K) q := algebraMap_poly_K q
  have hqP : x ∈ R.nonunits := by
    have : algebraMap k[X] S q ∈ P := by
      have hqp : q ∈ p := Submodule.IsPrincipal.generator_mem p
      exact hqp
    rw [mem_primeOf, hxS] at this
    exact this
  have hres := residue_sep S hR hk ht ⟨q, hq0, hxt ▸ hqP⟩ (fun a => ⟨a, 1, by
      rw [map_one]; exact vs_one_not_mem_nonunits R, by rw [map_one, mul_one]; exact algebraMap_poly_K a⟩)
  have hDπ : KaehlerDifferential.D k K (piR k K R) ≠ 0 := by
    rw [hπw]; exact smul_ne_zero hw0 hS.dt_ne
  obtain ⟨r, hr, hr', hrϖ⟩ := diff_unif_unit R hk _ hπR hgen hDπ hϖ hϖu hϖ0 hres
  have hg : KaehlerDifferential.D k K x =
      aeval (tt k K) (derivative q) • KaehlerDifferential.D k K (tt k K) := by
    rw [hxt, Derivation.map_aeval]
  obtain ⟨c, hc, hc', hgc⟩ := diff_order R hk _ hgen hϖ hϖ0 hr hr' hrϖ (tt k K) (wR k K R) hπw
    hS.dt_ne x hx0 n hn hx1 hx2 _ hg
  have hgR : aeval (tt k K) (derivative q) ∈ R := aeval_mem_of hk ht _
  have hg' : aeval (tt k K) (derivative q) ∉ R.nonunits := by
    intro hcon
    obtain ⟨a, b, hab⟩ := hqirr.separable
    have h1 := congrArg (aeval (tt k K)) hab
    rw [map_add, map_mul, map_mul, map_one] at h1
    have : (1 : K) ∈ R.nonunits := by
      rw [← h1]
      refine R.nonunits.add_mem ?_ ?_
      · exact vs_mul_mem_nonunits (aeval_mem_of hk ht a) (hxt ▸ hqP)
      · exact vs_mul_mem_nonunits (aeval_mem_of hk ht b) hcon
    exact vs_one_not_mem_nonunits R this
  obtain ⟨hc0, hcinv⟩ := vs_unit_of_mem_not_nonunits hc hc'
  obtain ⟨hg0, hginv⟩ := vs_unit_of_mem_not_nonunits hgR hg'
  have e1 : ϖ ^ (n - 1) * wR k K R = aeval (tt k K) (derivative q) * c⁻¹ := by
    rw [hgc]; field_simp
  refine ⟨?_, ?_⟩
  · rw [e1]; exact R.mul_mem _ _ hgR hcinv
  · rw [e1, mul_inv, inv_inv]; exact R.mul_mem _ _ hginv hc

theorem FFd_fin (hS : FFSetting k K) (m : ℤ) :
    polyDual (Algebra.traceForm (RatFunc k) K) (Mm k K m) = Mm k K (1 - m) := by
  set S := integralClosure k[X] K
  have : Module.Finite k[X] S := IsIntegralClosure.finite k[X] (RatFunc k) K S
  have : Module.IsTorsionFree k[X] K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 algebraMap_poly_K_injective
  have : Module.IsTorsionFree k[X] S := IsIntegralClosure.isTorsionFree k[X] K
  have hchar : ∀ p : Ideal k[X], p.IsMaximal → CharZero (k[X] ⧸ p) := by
    intro p hp
    let := Ideal.Quotient.field p
    exact charZero_of_injective_algebraMap (algebraMap k (k[X] ⧸ p)).injective
  have hdvr : ∀ R : ValuationSubring K, PlA k[X] R → IsDiscreteValuationRing R :=
    fun R hR => FFP_dvr hS R ((plA_poly_iff R).1 hR).1
  ext w
  have key := dual_lat (A := k[X]) (S := S) (RatFunc k) hchar hdvr (fun R => wR k K R)
    (fun R hR => HW_fin hS R hR) m w
  rw [mem_Mm, ← key]
  constructor
  · intro h x hx
    have := h x ((mem_Mm m x).2 hx)
    rw [Algebra.traceForm_apply] at this
    obtain ⟨y, hy⟩ := this
    exact ⟨y, hy⟩
  · intro h x hx
    obtain ⟨y, hy⟩ := h x ((mem_Mm m x).1 hx)
    rw [Algebra.traceForm_apply]
    exact ⟨y, hy⟩

end Fin

section Inf

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

lemma mem_Nm [FiniteDimensional (RatFunc k) K] (m : ℤ) (h : K) :
    h ∈ Nm k K m ↔ ∀ R : ValuationSubring K, PlA (Oinf k) R → (wR k K R ^ m)⁻¹ * h ∈ R := by
  simp only [Nm, Submodule.mem_iInf]
  constructor
  · intro H R hR
    obtain ⟨hP, ht⟩ := (plA_Oinf_iff R).1 hR
    exact H R hP ht
  · intro H R hP ht
    exact H R ((plA_Oinf_iff R).2 ⟨hP, ht⟩)

variable [CharZero k] [FiniteDimensional (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]

lemma HW_inf (hS : FFSetting k K)
    (hmax : IsLocalRing.maximalIdeal (Oinf k) = Ideal.span {piInf})
    (hfrac : ∀ c : RatFunc k, c ∈ Oinf k → ∃ P Q : k[X], Q.coeff 0 ≠ 0 ∧
      algebraMap (RatFunc k) K c * aeval (tt k K)⁻¹ Q = aeval (tt k K)⁻¹ P)
    (R : ValuationSubring K) (hR : PlA (Oinf k) R) :
    wR k K R * tt k K ^ 2 ≠ 0 ∧ ∀ ϖ : K, ϖ ≠ 0 → ϖ ∈ R.nonunits →
      (∀ z ∈ R.nonunits, ϖ⁻¹ * z ∈ R) → ∀ n : ℕ, 1 ≤ n →
      GenAt R ((Ideal.map (algebraMap (Oinf k) (integralClosure (Oinf k) K))
        ((primeOf (integralClosure (Oinf k) K) R hR).under (Oinf k)) :
          Ideal (integralClosure (Oinf k) K)) :
        FractionalIdeal (integralClosure (Oinf k) K)⁰ K) (ϖ ^ n) →
      ϖ ^ (n - 1) * (wR k K R * tt k K ^ 2) ∈ R ∧
        (ϖ ^ (n - 1) * (wR k K R * tt k K ^ 2))⁻¹ ∈ R := by
  set S := integralClosure (Oinf k) K
  obtain ⟨⟨hk, hRtop⟩, ht⟩ := (plA_Oinf_iff R).1 hR
  have hPl : IsPlace k K R := ⟨hk, hRtop⟩
  obtain ⟨hπR, hgen, hπw, hw0⟩ := FFP_piR hS R hPl
  have ht0 : tt k K ≠ 0 := by intro h; rw [h] at ht; exact ht R.zero_mem
  refine ⟨mul_ne_zero hw0 (pow_ne_zero _ ht0), ?_⟩
  intro ϖ hϖ0 hϖ hϖu n hn hG
  set P := primeOf S R hR
  have hPm : P.IsMaximal := primeOf_isMaximal hR
  have hint : Algebra.IsIntegral (Oinf k) S := IsIntegralClosure.isIntegral_algebra (Oinf k) K
  set p := P.under (Oinf k)
  have hpm : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  have hpq : p = Ideal.span {piInf} := by rw [← hmax]; exact IsLocalRing.eq_maximalIdeal hpm
  set x : K := (tt k K)⁻¹ with hxdef
  have hx0 : x ≠ 0 := inv_ne_zero ht0
  have hxO : algebraMap (Oinf k) K piInf = x := by
    show algebraMap (RatFunc k) K RatFunc.X⁻¹ = _
    rw [map_inv₀]; rfl
  have hxS : algebraMap S K (algebraMap (Oinf k) S piInf) = x := by
    rw [← IsScalarTower.algebraMap_apply, hxO]
  have hGx : GenAt R ((Ideal.map (algebraMap (Oinf k) S) p : Ideal S) : FractionalIdeal S⁰ K) x := by
    rw [hpq, Ideal.map_span, Set.image_singleton, ← hxS]
    exact GenAt_span_singleton (S_mem_of_PlA hR) _ (by rw [hxS]; exact hx0)
  have hx1 : (ϖ ^ n)⁻¹ * x ∈ R := GenAt_unique hG hGx
  have hx2 : x⁻¹ * ϖ ^ n ∈ R := GenAt_unique hGx hG
  have hxn : x ∈ R.nonunits := vs_inv_mem_nonunits ht
  have hres := residue_sep S hR hk (vs_nonunits_mem hxn) ⟨X, X_ne_zero, by rw [aeval_X]; exact hxn⟩
    (fun a => by
      obtain ⟨P, Q, hQ0, he⟩ := hfrac a a.2
      refine ⟨P, Q, ?_, he⟩
      intro hcon
      have hsplit : aeval x Q = algebraMap k K (Q.coeff 0) + aeval x Q.divX * x := by
        conv_lhs => rw [← divX_mul_X_add Q]
        rw [map_add, map_mul, aeval_X, aeval_C, add_comm]
      rw [hsplit] at hcon
      have h1 : algebraMap k K (Q.coeff 0) ∈ R.nonunits := by
        have := R.nonunits.sub_mem hcon
          (vs_mul_mem_nonunits (aeval_mem_of hk (vs_nonunits_mem hxn) Q.divX) hxn)
        simpa using this
      have h2 := vs_mul_mem_nonunits (hk (Q.coeff 0)⁻¹) h1
      rw [← map_mul, inv_mul_cancel₀ hQ0, map_one] at h2
      exact vs_one_not_mem_nonunits R h2)
  have hDπ : KaehlerDifferential.D k K (piR k K R) ≠ 0 := by
    rw [hπw]; exact smul_ne_zero hw0 hS.dt_ne
  obtain ⟨r, hr, hr', hrϖ⟩ := diff_unif_unit R hk _ hπR hgen hDπ hϖ hϖu hϖ0 hres
  have hg : KaehlerDifferential.D k K x =
      (-(tt k K)⁻¹ ^ 2) • KaehlerDifferential.D k K (tt k K) := by
    rw [hxdef, Derivation.leibniz_inv]
  obtain ⟨c, hc, hc', hgc⟩ := diff_order R hk _ hgen hϖ hϖ0 hr hr' hrϖ (tt k K) (wR k K R) hπw
    hS.dt_ne x hx0 n hn hx1 hx2 _ hg
  obtain ⟨hc0, hcinv⟩ := vs_unit_of_mem_not_nonunits hc hc'
  have e1 : ϖ ^ (n - 1) * (wR k K R * tt k K ^ 2) = -c⁻¹ := by
    have : ϖ ^ (n - 1) * wR k K R = -(tt k K)⁻¹ ^ 2 * c⁻¹ := by rw [hgc]; field_simp
    rw [← mul_assoc, this]; field_simp
  refine ⟨?_, ?_⟩
  · rw [e1]; exact R.neg_mem _ hcinv
  · rw [e1, inv_neg, inv_inv]; exact R.neg_mem _ hc

theorem FFd_inf (hS : FFSetting k K)
    (hmax : IsLocalRing.maximalIdeal (Oinf k) = Ideal.span {piInf})
    (hfrac : ∀ c : RatFunc k, c ∈ Oinf k → ∃ P Q : k[X], Q.coeff 0 ≠ 0 ∧
      algebraMap (RatFunc k) K c * aeval (tt k K)⁻¹ Q = aeval (tt k K)⁻¹ P)
    (m : ℤ) :
    infDual2 (Algebra.traceForm (RatFunc k) K) (Nm k K m) = Nm k K (1 - m) := by
  set S := integralClosure (Oinf k) K
  have : Module.Finite (Oinf k) S := IsIntegralClosure.finite (Oinf k) (RatFunc k) K S
  have : Module.IsTorsionFree (Oinf k) K := Module.isTorsionFree_iff_algebraMap_injective.2 (by
    intro a b h
    have h' : algebraMap (RatFunc k) K (a : RatFunc k) = algebraMap (RatFunc k) K (b : RatFunc k) := h
    exact Subtype.ext ((algebraMap (RatFunc k) K).injective h'))
  have : Module.IsTorsionFree (Oinf k) S := IsIntegralClosure.isTorsionFree (Oinf k) K
  have hchar : ∀ p : Ideal (Oinf k), p.IsMaximal → CharZero (Oinf k ⧸ p) := by
    intro p hp
    let := Ideal.Quotient.field p
    let φ : k →+* Oinf k := (algebraMap k (RatFunc k)).codRestrict (Oinf k) algebraMap_mem_Oinf
    exact charZero_of_injective_ringHom ((Ideal.Quotient.mk p).comp φ).injective
  have hdvr : ∀ R : ValuationSubring K, PlA (Oinf k) R → IsDiscreteValuationRing R :=
    fun R hR => FFP_dvr hS R ((plA_Oinf_iff R).1 hR).1
  set T : K := tt k K ^ 2 with hTdef
  have hT0 : T ≠ 0 := by
    have : tt k K ≠ 0 := by
      intro h
      have h' : algebraMap (RatFunc k) K RatFunc.X = algebraMap (RatFunc k) K 0 := by
        rw [map_zero]; exact h
      exact RatFunc.X_ne_zero ((algebraMap (RatFunc k) K).injective h')
    exact pow_ne_zero _ this
  have hTX : algebraMap (RatFunc k) K (RatFunc.X ^ 2) = T := by rw [map_pow]; rfl
  -- membership in Nm through the weights w T
  have hNm : ∀ j : ℤ, ∀ h : K, h ∈ Nm k K j ↔
      ∀ R, PlA (Oinf k) R → ((wR k K R * T) ^ j)⁻¹ * (T ^ j * h) ∈ R := by
    intro j h
    rw [mem_Nm]
    refine forall₂_congr fun R _ => ?_
    rw [mul_zpow, mul_inv, mul_assoc, ← mul_assoc ((T ^ j)⁻¹), inv_mul_cancel₀ (zpow_ne_zero j hT0),
      one_mul]
  have htr : ∀ y : K, RatFunc.X ^ 2 * Algebra.trace (RatFunc k) K y =
      Algebra.trace (RatFunc k) K (T * y) := by
    intro y
    rw [← hTX, ← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]
  ext w
  have key := dual_lat (A := Oinf k) (S := S) (RatFunc k) hchar hdvr (fun R => wR k K R * T)
    (fun R hR => HW_inf hS hmax hfrac R hR) m (T ^ (1 - m) * w)
  rw [hNm (1 - m), ← key]
  show (∀ x ∈ Nm k K m, RatFunc.X ^ 2 * Algebra.traceForm (RatFunc k) K x w ∈ Oinf k) ↔ _
  have hid : ∀ x : K, T * (x * w) = T ^ m * x * (T ^ (1 - m) * w) := by
    intro x
    have : T ^ m * T ^ (1 - m) = T := by
      rw [← zpow_add₀ hT0]; simp
    calc T * (x * w) = (T ^ m * T ^ (1 - m)) * (x * w) := by rw [this]
      _ = _ := by ring
  constructor
  · intro h x' hx'
    set x := (T ^ m)⁻¹ * x'
    have hxx : T ^ m * x = x' := by
      simp only [x]; rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero m hT0), one_mul]
    have hx : x ∈ Nm k K m := by rw [hNm m, hxx]; exact hx'
    have := h x hx
    rw [Algebra.traceForm_apply, htr, hid, hxx] at this
    exact ⟨⟨_, this⟩, rfl⟩
  · intro h x hx
    have hx' := (hNm m x).1 hx
    obtain ⟨y, hy⟩ := h (T ^ m * x) hx'
    rw [Algebra.traceForm_apply, htr, hid, ← hy]
    exact y.2

end Inf

section FFMain

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

/-! FF-d : trace duality of the canonical lattices (the different equals div dt) -/
theorem FFd (hS : FFSetting k K) (m : ℤ) :
    polyDual (Algebra.traceForm (RatFunc k) K) (Mm k K m) = Mm k K (1 - m) ∧
      infDual2 (Algebra.traceForm (RatFunc k) K) (Nm k K m) = Nm k K (1 - m) := by
  have := hS.charZero
  have := hS.fin
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  exact ⟨FFd_fin hS m, FFd_inf hS maxIdeal_Oinf (fun c hc => oinf_frac c hc) m⟩

end FFMain

end

end PsiFibrePluriRank
