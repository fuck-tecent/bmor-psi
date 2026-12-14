import Conjectures.Goldbach.FctCube10.CleanSquareClasses
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.ClassGroup.Basic

namespace IsDedekindDomain
open scoped WithZero nonZeroDivisors
noncomputable section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
namespace HeightOneSpectrum

theorem valuationOfNeZeroMod_mk_eq_one_iff (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (u : Units.ModPow K n) = 1 ↔ (n : ℤ) ∣ (v.valuationOfNeZero u).toAdd := by
  change (Int.quotientZMultiplesNatEquivZMod n)
    (QuotientAddGroup.mk (v.valuationOfNeZero u).toAdd) = 0 ↔ _
  rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff, Int.mem_zmultiples_iff]

theorem valuationOfNeZero_eq_one_of_span_eq {v q : HeightOneSpectrum R} {r : R} {w : Kˣ}
    (hq : Ideal.span {r} = q.asIdeal) (ha : (w : K) = algebraMap R K r) (hne : v ≠ q) :
    v.valuationOfNeZero w = 1 := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq, ha, WithZero.coe_one, valuation_eq_one_iff_notMem]
  intro h
  apply hne
  apply HeightOneSpectrum.ext
  symm
  apply q.isMaximal.eq_of_le v.isPrime.ne_top
  rw [← hq, Ideal.span_singleton_le_iff_mem]
  exact h

open FractionalIdeal
theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (u : Kˣ) :
    (v.valuationOfNeZero u).toAdd = -count K v (spanSingleton R⁰ (u : K)) := by
  let p := IsLocalization.sec R⁰ (u : K)
  have hc : spanSingleton R⁰ (u : K) =
      spanSingleton R⁰ (algebraMap R K (p.2 : R))⁻¹ * ↑(Ideal.span {p.1}) := by
    rw [coeIdeal_span_singleton, ← map_mul, mul_comm, ← div_eq_mul_inv]
    exact congrArg _ ((div_eq_iff (IsLocalization.map_units K p.2).ne_zero).mpr
      (IsLocalization.sec_spec R⁰ (u : K)).symm).symm
  rw [count_well_defined K v (spanSingleton_ne_zero_iff.mpr u.ne_zero) hc, neg_sub]
  unfold valuationOfNeZero
  change (-((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {p.1})).factors : ℤ) -
    -((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p.2 : R)})).factors : ℤ)) = _
  exact neg_sub_neg _ _

theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-count K v (spanSingleton R⁰ x)) := by
  let u := Units.mk0 x hx
  change v.valuation K u = WithZero.exp (-count K v (spanSingleton R⁰ (u : K)))
  rw [← toAdd_valuationOfNeZero, ← valuationOfNeZero_eq]
  rfl

theorem valuationOfNeZeroMod_square (v : HeightOneSpectrum R) (u : Kˣ)
    (h : ∃ z : K, v.valuation K u = v.valuation K z ^ 2) :
    v.valuationOfNeZeroMod 2 (u : Units.ModPow K 2) = 1 := by
  obtain ⟨z, hz⟩ := h
  have hne : z ≠ 0 := by
    rintro rfl
    exact ((v.valuation K).ne_zero_iff.mpr u.ne_zero) (by simp at hz)
  have hv : v.valuationOfNeZero u = v.valuationOfNeZero (Units.mk0 z hne) ^ 2 := by
    rw [← WithZero.coe_inj, WithZero.coe_pow, valuationOfNeZero_eq, valuationOfNeZero_eq]
    exact hz
  rw [valuationOfNeZeroMod_mk_eq_one_iff, hv, Int.toAdd_pow]
  exact dvd_mul_left _ _

end HeightOneSpectrum

open FractionalIdeal hiding div_one
open HeightOneSpectrum

private theorem cube_units (x : Kˣ)
    (h : ∀ v : HeightOneSpectrum R, v.valuationOfNeZero x = 1) :
    ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = x := by
  have hr (y : Kˣ) (hy : ∀ v : HeightOneSpectrum R, v.valuationOfNeZero y = 1) :
      (y : K) ∈ (algebraMap R K).range := by
    apply mem_integers_of_valuation_le_one K
    intro v
    rw [← valuationOfNeZero_eq, hy, WithZero.coe_one]
  obtain ⟨a, ha⟩ := hr x h
  obtain ⟨b, hb⟩ := hr x⁻¹ (by intro v; rw [map_inv, h, inv_one])
  have hab : a * b = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, ha, hb, map_one, x.mul_inv]
  exact ⟨⟨a, b, hab, (mul_comm _ _).trans hab⟩, Units.ext ha⟩

/-- Divide all ideal exponents at once.  The trivial class group makes the
resulting fractional ideal principal, leaving a global unit as remainder. -/
private theorem cube_divisor_root [Subsingleton (ClassGroup R)] (u : Kˣ) (n : ℕ)
    (hu : ∀ v : HeightOneSpectrum R, v.valuationOfNeZeroMod n (u : Units.ModPow K n) = 1) :
    ∃ z : Kˣ, ∀ v : HeightOneSpectrum R, v.valuationOfNeZero (u / z ^ n) = 1 := by
  let J := spanSingleton R⁰ (u : K)
  let e := fun v : HeightOneSpectrum R => count K v J / (n : ℤ)
  have hs : ∀ᶠ v in Filter.cofinite, e v = 0 :=
    (finite_factors J).mono (fun v hv => by simp only [e, hv, Int.zero_ediv])
  let I := ∏ᶠ w : HeightOneSpectrum R, (w.asIdeal : FractionalIdeal R⁰ K) ^ e w
  have hI : I ≠ 0 :=
    finprod_ne_zero fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot)
  obtain ⟨t, ht⟩ := (FractionalIdeal.isPrincipal_iff I).mp
    (ClassGroup.isPrincipal_coeSubmodule_of_isUnit I (IsUnit.mk0 I hI))
  let z := Units.mk0 t (spanSingleton_ne_zero_iff.mp (ht ▸ hI))
  refine ⟨z, ?_⟩
  intro v
  have hd := (valuationOfNeZeroMod_mk_eq_one_iff v n u).mp (hu v)
  rw [toAdd_valuationOfNeZero, dvd_neg] at hd
  have hz : spanSingleton R⁰ (z : K) = I := ht.symm
  rw [map_div, map_pow, div_eq_one]
  apply Multiplicative.toAdd.injective
  rw [Int.toAdd_pow, toAdd_valuationOfNeZero, toAdd_valuationOfNeZero, hz,
      show count K v I = e v from count_finprod K v e hs, neg_mul, mul_comm]
  exact congrArg Neg.neg (Int.mul_ediv_cancel' hd).symm

theorem selmerGroup_empty [Subsingleton (ClassGroup R)] {n : ℕ} :
    selmerGroup (R := R) (K := K) (S := ∅) (n := n) =
      (Units.ModPow.map (algebraMap R K : R →* K) n).range := by
  apply le_antisymm
  · intro x
    induction x using QuotientGroup.induction_on with
    | H u =>
      intro hx
      obtain ⟨z, hz⟩ := cube_divisor_root (R := R) u n (fun v => hx v (Set.notMem_empty v))
      obtain ⟨a, ha⟩ := cube_units (R := R) _ hz
      refine ⟨(a : Units.ModPow R n), ?_⟩
      rw [Units.ModPow.map_mk, ha, QuotientGroup.mk_div, QuotientGroup.mk_pow,
          Units.ModPow.pow_eq_one, div_one]
  · rintro _ ⟨a, rfl⟩
    induction a using QuotientGroup.induction_on with
    | H r =>
      intro v _
      exact v.valuation_of_unit_mod_eq n r

end
end IsDedekindDomain
