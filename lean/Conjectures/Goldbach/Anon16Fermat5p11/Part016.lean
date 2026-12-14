import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.NumberField.Units.Basic

/- Adapted from our verified (5,5,7) Part045. -/
namespace F511Field
open IsDedekindDomain FractionalIdeal NumberField
open scoped nonZeroDivisors

section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]



theorem principal_value (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-count K v (spanSingleton R⁰ x)) := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective R x
  have ha : a ≠ 0 := by
    intro h
    exact hx (by rw [← he, h, map_zero, zero_div])
  have hi : spanSingleton R⁰ x ≠ 0 := spanSingleton_ne_zero_iff.mpr hx
  have hfac : spanSingleton R⁰ x = spanSingleton R⁰ ((algebraMap R K) b)⁻¹ *
      (↑(Ideal.span {a}) : FractionalIdeal R⁰ K) := by
    rw [← he, div_eq_mul_inv, mul_comm, map_mul, coeIdeal_span_singleton]
  rw [count_well_defined K v hi hfac, ← he, Valuation.map_div, v.valuation_of_algebraMap,
    v.valuation_of_algebraMap, v.intValuation_if_neg ha, v.intValuation_if_neg
    (nonZeroDivisors.ne_zero hb), ← WithZero.exp_sub, WithZero.exp_inj]
  omega

theorem even_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0)
    (h : ∃ z : K, v.valuation K x = v.valuation K z ^ 2) :
    (2 : ℤ) ∣ count K v (spanSingleton R⁰ x) := by
  obtain ⟨z, hz⟩ := h
  have hz0 : z ≠ 0 := by
    intro h0
    exact ((v.valuation K).ne_zero_iff.mpr hx) (by simpa [h0] using hz)
  rw [principal_value v hx, principal_value v hz0, pow_two, ← WithZero.exp_add,
    WithZero.exp_inj] at hz
  exact ⟨count K v (spanSingleton R⁰ z), by omega⟩

theorem ideal_square {I : FractionalIdeal R⁰ K} (hi : I ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, (2 : ℤ) ∣ count K v I) :
    ∃ J : FractionalIdeal R⁰ K, J ^ 2 = I := by
  classical
  have hf := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)
  refine ⟨∏ v ∈ hf.toFinset, (v.asIdeal : FractionalIdeal R⁰ K) ^ (count K v I / 2), ?_⟩
  refine Eq.trans ?_ (finprod_heightOneSpectrum_factorization' K hi)
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := hf.toFinset), ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_natCast, ← zpow_mul]
    exact congrArg ((v.asIdeal : FractionalIdeal R⁰ K) ^ ·) (Int.ediv_mul_cancel (h v))
  · intro v hv
    exact hf.mem_toFinset.mpr (fun he => hv (by simp only [he, zpow_zero]))

theorem unit_square [IsPrincipalIdealRing R] {x : K} (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, ∃ z : K, v.valuation K x = v.valuation K z ^ 2) :
    ∃ u : Rˣ, ∃ y : K, x = algebraMap R K (u : R) * y ^ 2 := by
  obtain ⟨J, hJ⟩ := ideal_square (spanSingleton_ne_zero_iff.mpr hx)
    (fun v => even_count v hx (h v))
  obtain ⟨y, hy⟩ := (FractionalIdeal.isPrincipal_iff J).mp inferInstance
  rw [hy, ← map_pow, spanSingleton_eq_spanSingleton] at hJ
  obtain ⟨u, hu⟩ := hJ
  exact ⟨u, y, by rw [← hu, Units.smul_def, Algebra.smul_def]⟩

end

end F511Field
