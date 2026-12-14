import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.NumberField.Units.Basic

namespace Fermat57.PID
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

theorem norm_one_unit_square {K : Type*} [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] {x : K} (hn : IsSquare (Algebra.norm ℚ x))
    (h : ∀ v : HeightOneSpectrum (𝓞 K), ∃ z : K, v.valuation K x = v.valuation K z ^ 2) :
    ∃ u : (𝓞 K)ˣ, Algebra.norm ℤ (u : 𝓞 K) = 1 ∧ ∃ y : K, x = ((u : 𝓞 K) : K) * y ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨1, by simp, 0, by simp [hx]⟩
  obtain ⟨u, y, he⟩ := unit_square (R := 𝓞 K) hx h
  change x = ((u : 𝓞 K) : K) * y ^ 2 at he
  refine ⟨u, ?_, y, he⟩
  rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with hp | hm
  · exact hp
  obtain ⟨t, ht⟩ := hn
  have hy : y ≠ 0 := by
    intro h0
    exact hx (by simp [he, h0])
  have hy' : Algebra.norm ℚ y ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hy
  rw [he, map_mul, map_pow, ← Algebra.coe_norm_int, hm, Int.cast_neg,
    Int.cast_one, neg_one_mul, ← pow_two] at ht
  exact ((not_lt.mpr (sq_nonneg t)) (ht ▸ neg_neg_of_pos (sq_pos_of_ne_zero hy'))).elim

end Fermat57.PID
