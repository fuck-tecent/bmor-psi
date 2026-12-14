import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.WeightedOrder
section

noncomputable section

open scoped ENNReal

namespace Finsupp

theorem weight_ne_top {σ : Type*} {w : σ → ℝ≥0∞} (hw : ∀ j, w j ≠ ⊤) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≠ ⊤ := by
  rw [Finsupp.weight_apply, Finsupp.sum, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
  exact fun j _ ↦ lt_top_iff_ne_top.mpr
    (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hw j))

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {w : σ → ℝ≥0∞} {μ : σ →₀ ℕ} {P Q : MvPolynomial σ R}

def weightedOrder (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  P.support.inf (Finsupp.weight w)

theorem weightedOrder_le_of_coeff_ne_zero (h : P.coeff μ ≠ 0) :
    weightedOrder w P ≤ Finsupp.weight w μ :=
  Finset.inf_le (mem_support_iff.mpr h)

theorem le_weightedOrder {c : ℝ≥0∞} (h : ∀ μ, P.coeff μ ≠ 0 → c ≤ Finsupp.weight w μ) :
    c ≤ weightedOrder w P :=
  Finset.le_inf fun _ hμ ↦ h _ (mem_support_iff.mp hμ)

theorem exists_coeff_ne_zero_weightedOrder_eq (w : σ → ℝ≥0∞) (hP : P ≠ 0) :
    ∃ μ, P.coeff μ ≠ 0 ∧ weightedOrder w P = Finsupp.weight w μ := by
  obtain ⟨μ, hμ, h⟩ :=
    Finset.exists_mem_eq_inf P.support (support_nonempty.mpr hP) (Finsupp.weight w)
  exact ⟨μ, mem_support_iff.mp hμ, h⟩

@[simp]
theorem weightedOrder_zero : weightedOrder w (0 : MvPolynomial σ R) = ⊤ := by
  rw [weightedOrder, support_zero, Finset.inf_empty]

theorem weightedOrder_eq_top_iff (hw : ∀ j, w j ≠ ⊤) : weightedOrder w P = ⊤ ↔ P = 0 := by
  refine ⟨fun h ↦ by_contra fun hP ↦ ?_, fun h ↦ by rw [h, weightedOrder_zero]⟩
  obtain ⟨μ, _, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  exact Finsupp.weight_ne_top hw μ (hval ▸ h)

theorem weightedOrder_monomial {a : R} (ha : a ≠ 0) :
    weightedOrder w (monomial μ a) = Finsupp.weight w μ := by
  classical
  rw [weightedOrder, support_monomial, ite_eq_right ha, Finset.inf_singleton]

@[simp]
theorem weightedOrder_one [Nontrivial R] : weightedOrder w (1 : MvPolynomial σ R) = 0 := by
  have h1 : (1 : MvPolynomial σ R) = monomial 0 1 := by rw [monomial_zero', C_1]
  rw [h1, weightedOrder_monomial (one_ne_zero (α := R)), map_zero]

theorem le_weightedOrder_add (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    min (weightedOrder w P) (weightedOrder w Q) ≤ weightedOrder w (P + Q) := by
  refine le_weightedOrder fun μ hμ ↦ ?_
  have hor : P.coeff μ ≠ 0 ∨ Q.coeff μ ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hμ (by simp [hc.1, hc.2])
  rcases hor with h | h
  · exact le_trans (min_le_left _ _) (weightedOrder_le_of_coeff_ne_zero h)
  · exact le_trans (min_le_right _ _) (weightedOrder_le_of_coeff_ne_zero h)

theorem le_weightedOrder_add_const {c A : ℝ≥0∞}
    (h : ∀ μ, Q.coeff μ ≠ 0 → A ≤ Finsupp.weight w μ + c) : A ≤ weightedOrder w Q + c := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [weightedOrder_zero, top_add]; exact le_top
  · obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
    rw [hval]
    exact h μ hμ

theorem add_le_weightedOrder_mul (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    weightedOrder w P + weightedOrder w Q ≤ weightedOrder w (P * Q) := by
  classical
  refine le_weightedOrder fun μ hμ ↦ ?_
  rw [coeff_mul] at hμ
  obtain ⟨⟨a, b⟩, hab, H⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Finset.mem_antidiagonal] at hab
  calc weightedOrder w P + weightedOrder w Q
      ≤ Finsupp.weight w a + Finsupp.weight w b := by
        exact add_le_add (weightedOrder_le_of_coeff_ne_zero (left_ne_zero_of_mul H))
          (weightedOrder_le_of_coeff_ne_zero (right_ne_zero_of_mul H))
    _ = Finsupp.weight w μ := by rw [← map_add, hab]

theorem weightedOrder_mul [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · rw [zero_mul, weightedOrder_zero, top_add]
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [mul_zero, weightedOrder_zero, add_top]
  refine le_antisymm ?_ (add_le_weightedOrder_mul w P Q)
  obtain ⟨ν, hν, hmν⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  obtain ⟨ρ, hρ, hmρ⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
  set m := weightedOrder w P with hm
  set n := weightedOrder w Q with hn
  have hmtop : m ≠ ⊤ := hmν ▸ Finsupp.weight_ne_top hw ν
  have hntop : n ≠ ⊤ := hmρ ▸ Finsupp.weight_ne_top hw ρ
  have hP₀ : weightedHomogeneousComponent w m P ≠ 0 := fun h ↦ hν <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) m P ν
    rw [h, ite_eq_left hmν.symm] at h2
    simpa using h2.symm
  have hQ₀ : weightedHomogeneousComponent w n Q ≠ 0 := fun h ↦ hρ <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) n Q ρ
    rw [h, ite_eq_left hmρ.symm] at h2
    simpa using h2.symm
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp (mul_ne_zero hP₀ hQ₀)
  have hdeg : Finsupp.weight w μ = m + n :=
    IsWeightedHomogeneous.mul (weightedHomogeneousComponent_isWeightedHomogeneous m P)
      (weightedHomogeneousComponent_isWeightedHomogeneous n Q) hμ
  have key : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), p.1 + p.2 = μ → P.coeff p.1 ≠ 0 → Q.coeff p.2 ≠ 0 →
      Finsupp.weight w p.1 = m ∧ Finsupp.weight w p.2 = n := by
    intro p hp h1 h2
    have e1 : m ≤ Finsupp.weight w p.1 := weightedOrder_le_of_coeff_ne_zero h1
    have e2 : n ≤ Finsupp.weight w p.2 := weightedOrder_le_of_coeff_ne_zero h2
    have esum : Finsupp.weight w p.1 + Finsupp.weight w p.2 = m + n := by
      rw [← map_add, hp, hdeg]
    exact ⟨(ENNReal.add_left_inj hntop).mp (le_antisymm
        (le_trans (add_le_add le_rfl e2) (le_of_eq esum)) (add_le_add e1 le_rfl)),
      (ENNReal.add_right_inj hmtop).mp (le_antisymm
        (le_trans (add_le_add e1 le_rfl) (le_of_eq esum)) (add_le_add le_rfl e2))⟩
  have hcoeff : (P * Q).coeff μ = (weightedHomogeneousComponent w m P *
      weightedHomogeneousComponent w n Q).coeff μ := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases h1 : P.coeff p.1 = 0
    · rw [h1]; simp
    by_cases h2 : Q.coeff p.2 = 0
    · rw [h2]; simp
    obtain ⟨e1, e2⟩ := key p hp h1 h2
    rw [ite_eq_left e1, ite_eq_left e2]
  calc weightedOrder w (P * Q)
      ≤ Finsupp.weight w μ := weightedOrder_le_of_coeff_ne_zero (hcoeff ▸ hμ)
    _ = m + n := hdeg

theorem weightedOrder_pow [NoZeroDivisors R] [Nontrivial R] (hw : ∀ j, w j ≠ ⊤)
    (P : MvPolynomial σ R) (k : ℕ) : weightedOrder w (P ^ k) = k * weightedOrder w P := by
  induction k with
  | zero => rw [pow_zero, weightedOrder_one, Nat.cast_zero, zero_mul]
  | succ k ih =>
      rw [pow_succ, weightedOrder_mul hw, ih, Nat.cast_succ, add_mul, one_mul]

theorem weightedOrder_map {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) (P : MvPolynomial σ R) :
    weightedOrder w (map f P) = weightedOrder w P := by
  rw [weightedOrder, weightedOrder, support_map_of_injective P hf]

theorem weightedOrder_const_mul {c : ℝ≥0∞} (hc : c ≠ 0) (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) :
    weightedOrder (fun j ↦ c * w j) P = c * weightedOrder w P := by
  have hweight : ∀ μ : σ →₀ ℕ,
      Finsupp.weight (fun j ↦ c * w j) μ = c * Finsupp.weight w μ := by
    intro μ
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
  rcases eq_or_ne P 0 with rfl | hP
  · rw [weightedOrder_zero, weightedOrder_zero, ENNReal.mul_top hc]
  obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  refine le_antisymm ?_ (le_weightedOrder fun ν hν ↦ ?_)
  · rw [hval, ← hweight μ]
    exact weightedOrder_le_of_coeff_ne_zero hμ
  · rw [hweight ν]
    gcongr
    exact weightedOrder_le_of_coeff_ne_zero hν

example {a : R} (ha : a ≠ 0) : weightedOrder w (monomial μ a) = Finsupp.weight w μ :=
  weightedOrder_monomial ha

example [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q :=
  weightedOrder_mul hw P Q

example : weightedOrder (fun _ ↦ (1 : ℝ≥0∞))
      ((C 2 * X () : MvPolynomial Unit (ZMod 4)) * (C 2 * X ())) = ⊤ ∧
    weightedOrder (fun _ ↦ (1 : ℝ≥0∞)) (C 2 * X () : MvPolynomial Unit (ZMod 4))
      + weightedOrder (fun _ ↦ (1 : ℝ≥0∞)) (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 2 := by
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have horder : weightedOrder (fun _ ↦ (1 : ℝ≥0∞))
      (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 1 := by
    rw [C_mul_X_eq_monomial, weightedOrder_monomial h2]
    simp [Finsupp.weight_single]
  refine ⟨?_, by rw [horder]; norm_num⟩
  rw [C_mul_X_eq_monomial, monomial_mul_monomial, show (2 : ZMod 4) * 2 = 0 from by decide,
    monomial_zero, weightedOrder_zero]

example : weightedOrder (fun _ ↦ (⊤ : ℝ≥0∞)) (X () : MvPolynomial Unit ℚ) = ⊤ ∧
    (X () : MvPolynomial Unit ℚ) ≠ 0 := by
  refine ⟨?_, X_ne_zero ()⟩
  have hX : (X () : MvPolynomial Unit ℚ) = monomial (Finsupp.single () 1) 1 := by
    rw [← C_mul_X_eq_monomial, C_1, one_mul]
  rw [hX, weightedOrder_monomial (one_ne_zero (α := ℚ))]
  simp [Finsupp.weight_single]

end MvPolynomial

end

end

-- Adapted from ArithmeticHeights.FinitePlaceIdeal
section

open Ideal IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K] {σ : Type*} [Finite σ]

private theorem one_lt_absNorm_real (v : FinitePlace K) :
    (1 : ℝ) < (absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem apply_eq_inv_pow (v : FinitePlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    v (x : K) = (((absNorm v.maximalIdeal.asIdeal : ℝ))
      ^ (multiplicity v.maximalIdeal.asIdeal (span {x})))⁻¹ :=
  eq_inv_of_mul_eq_one_left (FinitePlace.apply_mul_absNorm_pow_eq_one v hx)

theorem apply_le_one (v : FinitePlace K) (z : 𝓞 K) : v ((z : K)) ≤ 1 := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · rw [apply_eq_inv_pow v h,
      inv_le_one₀ (pow_pos (lt_trans zero_lt_one (one_lt_absNorm_real v)) _)]
    exact one_le_pow₀ (one_lt_absNorm_real v).le

omit [Finite σ] in
private theorem mem_pow_of_le (v : FinitePlace K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : v ((x : K)) ≤ v ((y : K))) :
    x ∈ v.maximalIdeal.asIdeal ^ (multiplicity v.maximalIdeal.asIdeal (span {y})) := by
  set 𝔭 := v.maximalIdeal.asIdeal
  set n := multiplicity 𝔭 (span {y})
  set m := multiplicity 𝔭 (span {x})
  have hN := one_lt_absNorm_real v
  rw [apply_eq_inv_pow v hx, apply_eq_inv_pow v hy] at h
  have hnm : n ≤ m := by
    have h2 : ((absNorm 𝔭 : ℝ)) ^ n ≤ ((absNorm 𝔭 : ℝ)) ^ m := by
      have hp : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ n := by positivity
      have hq : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ m := by positivity
      rwa [inv_le_inv₀ hq hp] at h
    exact (pow_le_pow_iff_right₀ hN).1 h2
  have hdvd : 𝔭 ^ n ∣ span {x} := dvd_trans (pow_dvd_pow _ hnm) (pow_multiplicity_dvd _ _)
  exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.dvd_iff_le.1 hdvd)

omit [Finite σ] in

private theorem multiplicity_span_range (v : FinitePlace K) {x : σ → 𝓞 K} {i₀ : σ}
    (hi₀ : x i₀ ≠ 0) (hmax : ∀ i, v ((x i : K)) ≤ v ((x i₀ : K))) :
    multiplicity v.maximalIdeal.asIdeal (span (Set.range x))
      = multiplicity v.maximalIdeal.asIdeal (span {x i₀}) := by
  set 𝔭 := v.maximalIdeal.asIdeal with h𝔭
  have hprime : Prime 𝔭 := v.maximalIdeal.prime
  have hI0 : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₀ (by simpa using (Ideal.span_eq_bot.1 h) (x i₀) ⟨i₀, rfl⟩)
  have hs0 : span {x i₀} ≠ (⊥ : Ideal (𝓞 K)) := by
    simpa using mt Ideal.span_singleton_eq_bot.mp hi₀
  have hfI : FiniteMultiplicity 𝔭 (span (Set.range x)) :=
    FiniteMultiplicity.of_prime_left hprime hI0
  have hf0 : FiniteMultiplicity 𝔭 (span {x i₀}) := FiniteMultiplicity.of_prime_left hprime hs0
  refine le_antisymm (hf0.pow_dvd_iff_le_multiplicity.1 ?_) (hfI.pow_dvd_iff_le_multiplicity.1 ?_)
  · exact dvd_trans (pow_multiplicity_dvd _ _) (Ideal.dvd_iff_le.2
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span ⟨i₀, rfl⟩))))
  · refine Ideal.dvd_iff_le.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact mem_pow_of_le v h hi₀ (hmax i)

private theorem iSup_mul_absNorm_pow_eq_one (v : FinitePlace K) {x : σ → 𝓞 K}
    (hx : ∃ i, x i ≠ 0) :
    (⨆ i, v ((x i : K))) * ((absNorm v.maximalIdeal.asIdeal : ℝ)
      ^ (multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))) = 1 := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i ↦ v ((x i : K)))
  have hi₀ : x i₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := hx
    intro h
    have hle : v ((x j : K)) ≤ v ((x i₀ : K)) := hmax j
    rw [h] at hle
    have hpos : 0 < v ((x j : K)) := FinitePlace.pos_iff.2 (by simpa using hj)
    simp only [map_zero] at hle
    linarith
  have hsup : (⨆ i, v ((x i : K))) = v ((x i₀ : K)) :=
    le_antisymm (ciSup_le hmax)
      (le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₀)
  rw [hsup, multiplicity_span_range v hi₀ hmax]
  exact FinitePlace.apply_mul_absNorm_pow_eq_one v hi₀

theorem finprod_iSup_eq_inv_absNorm {x : σ → 𝓞 K} (hx : ∃ i, x i ≠ 0) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v ((x i : K))) = ((absNorm (span (Set.range x)) : ℝ))⁻¹ := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₁, hi₁⟩ := hx
  have hI : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₁ (by simpa using (Ideal.span_eq_bot.1 h) (x i₁) ⟨i₁, rfl⟩)
  have h1 : (Function.mulSupport fun v : FinitePlace K ↦ ⨆ i, v ((x i : K))).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport_int hi₁) ?_
    intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    intro hcon
    exact hv (le_antisymm (ciSup_le fun i ↦ apply_le_one v (x i))
      (hcon ▸ le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₁))
  have h2 : (Function.mulSupport fun v : FinitePlace K ↦
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))).Finite :=
    FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity (span (Set.range x)) (fun J ↦ ((absNorm J : ℝ)))
  refine eq_inv_of_mul_eq_one_left ?_
  have habs : ((absNorm (span (Set.range x)) : ℕ) : ℝ) = ∏ᶠ v : FinitePlace K,
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x))) := by
    have key := ((Nat.castRingHom ℝ).toMonoidHom.comp
        absNorm.toMonoidHom).map_finprod_of_preimage_one (by simp)
      (fun v : FinitePlace K ↦
        v.maximalIdeal.asIdeal ^ multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))
    rw [FinitePlace.finprod_finitePlace_pow_multiplicity hI] at key
    simpa using key
  rw [habs, ← finprod_mul_distrib h1 h2]
  exact finprod_eq_one_of_forall_eq_one fun v ↦ iSup_mul_absNorm_pow_eq_one v ⟨i₁, hi₁⟩

end NumberField.FinitePlace

end
